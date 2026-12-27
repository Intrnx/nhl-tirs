#!/usr/bin/env python3
"""Mise a jour des donnees du site « Tirs cadres NHL ».

Modes :
  python scripts/update.py --mode full   stats des joueurs (docs/players.json) + calendrier/resultats
  python scripts/update.py --mode live   calendrier sur 11 jours et tirs cadres des matchs termines
                                         ou en cours (docs/live.json)
  python scripts/update.py --mode wait   attend le prochain controle des compositions (workflow update-compos.yml)

Compositions du soir (cle « lu » de live.json) : compositions probables de NHL.com, puis absents officiels
de l'API NHL un peu avant le match. Si la page est illisible, le reste de la mise a jour continue sans elle.

Cotes de victoire des equipes (cle « od ») : cotes d'avant-match publiees par l'API NHL, sans nom de bookmaker.

Power play (docs/pp.json, puis « pu » dans live.json et « pq » dans players.json) : temps de jeu en superiorite
numerique et joueurs sur la glace, lus dans les feuilles de match officielles de NHL.com.

Lignes (docs/lines.json, puis « ln » dans players.json et dans les compositions de live.json) : lignes annoncees avant
chaque match par NHL.com. La page compare la ligne annoncee ce soir a celles des derniers matchs du joueur.

Source : API publique de la NHL (api-web.nhle.com). Aucune dependance externe.

Modele (calcule dans la page, a partir de players.json) :
  - rythme de tir de la saison (tirs cadres par minute, matchs recents un peu plus lourds), rapproche de celui
    des joueurs du meme poste avec un temps de jeu semblable, x temps de jeu attendu
  - ajustements : adversaire, domicile ou exterieur, equipe qui a joue la veille
  - part du temps de jeu en power play, et son evolution sur les derniers matchs
  - loi binomiale negative ; tous les reglages sont dans CF
  - buteur, passeur et decisif (but ou passe) : calcul a part, uniquement dans docs/index.html (voir EV)
Ce fichier contient aussi le modele des tirs cadres en Python : il sert au controle automatique (backtest) et aux tests.
"""
import argparse
import html as htmllib
import itertools
import json
import math
import os
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.request
from datetime import datetime, timedelta, timezone

try:
    from zoneinfo import ZoneInfo
except ImportError:  # Python < 3.9
    ZoneInfo = None

API = "https://api-web.nhle.com/v1"
LINEUPS_URL = "https://www.nhl.com/news/nhl-lineup-projections-2026-27-season"  # a changer chaque saison
DOCS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "docs")
PLAYERS_OUT = os.path.join(DOCS, "players.json")
LIVE_OUT = os.path.join(DOCS, "live.json")
PP_OUT = os.path.join(DOCS, "pp.json")
LINES_OUT = os.path.join(DOCS, "lines.json")
PREVIEWS = "https://www.nhl.com/news"
REPORTS = "https://www.nhl.com/scores/htmlreports"

MIN_GAMES = 5          # joueurs avec moins de matchs ignores
MAX_LINE = 6           # lignes calculees : 1+ a 6+
W_SEASON, W_LAST10 = 0.65, 0.35
MIX_WEIGHT = 0.3       # modele « mixte » du site
FORM_WEIGHT = 0.7      # modele « forme » du site : part des 10 derniers matchs (controle automatique)
RATE_LAST10 = 0.0      # part des 10 derniers matchs dans le rythme de tir : 0 = rythme de la saison (meilleur au test)
TOI_RECENT = 0.6       # temps de jeu attendu = 60 % moyenne des 5 derniers matchs + 40 % saison
TOI_MIN_SHARE = 0.5    # un match a moins de 50 % du temps de jeu habituel (blessure, exclusion) est ignore
FATIGUE = 0.95
EMP_WEIGHT = 0.25
# reglages trouves sur 2024-25 et 2025-26, controles sur 2026-27 (memes valeurs dans docs/index.html, voir CF)
CF = {"c": -0.012, "K": 8.7, "bF": 0.27, "bD": 0.35, "HL": 60, "HT": 3, "al": 0.77, "be": 1.09,
      "go": 0.82, "Ko": 6.4, "h": 0.016, "f": -0.025, "R": 1.104}
# power play, attaquants (F) et defenseurs (D) : x = part habituelle du temps de jeu en PP, u = effet de cette part sur
# le rythme du poste, v = effet d'un changement de role recent, c = recentrage
CFPP = {"F": {"x": 0.13, "u": 1.0, "v": 0.63, "c": 0.007}, "D": {"x": 0.06, "u": 2.69, "v": 1.54, "c": -0.011}}
PP_HL = 4              # demi-vie, en matchs, du role recent en power play
PP_GAMES, PP_DECAY = 4, 0.6   # unites de power play : 4 derniers matchs, chacun compte 0,6 fois le suivant
# temps de jeu moyen (secondes) par ligne d'attaque et par paire de defense : memes valeurs dans docs/index.html, voir LN
LINE_TOI = {"F": (1110, 1002, 870, 684), "D": (1344, 1218, 966, 900)}
LINE_MIN = 3           # lignes connues sur au moins 3 matchs du joueur, sinon pas d'ajustement
DAYS_BACK, DAYS_AHEAD = 3, 7
FINISHED = ("FINAL", "OFF")
STARTED = ("LIVE", "CRIT", "FINAL", "OFF")
PAUSE = 0.15
# sources des cotes de victoire dans l'API NHL (prolongation et tirs au but compris). Les autres sont ecartees :
# pari sur 60 minutes, ou equipes inversees.
ODDS_IDS = (7, 8, 9)


def fetch(path, tries=3):
    url = path if path.startswith("http") else API + path
    for i in range(tries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "nhl-tirs-cadres/2.0"})
            with urllib.request.urlopen(req, timeout=30) as r:
                return json.loads(r.read().decode("utf-8"))
        except Exception as e:  # noqa: BLE001
            if i == tries - 1:
                raise RuntimeError(f"Echec {url}: {e}") from e
            time.sleep(2 * (i + 1))


def fetch_text(url):
    req = urllib.request.Request(url, headers={"User-Agent": "nhl-tirs-cadres/2.0", "Accept": "text/html"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return r.read().decode("utf-8", "replace")


def name_of(o):
    if isinstance(o, dict):
        return o.get("default") or next(iter(o.values()), "")
    return o or ""


def toi_sec(t):
    """'18:32' -> 1112 secondes."""
    try:
        m, s = str(t).split(":")
        return int(m) * 60 + int(s)
    except (ValueError, AttributeError):
        return None


def us_today(now_utc):
    """Date du jour selon la NHL (heure de New York)."""
    if ZoneInfo:
        return now_utc.astimezone(ZoneInfo("America/New_York")).date()
    return (now_utc - timedelta(hours=5)).date()


def write_json(path, data, keep_if_same_except=None):
    """Ecrit le fichier ; si seul le champ donne change, garde l'ancien (evite des mises a jour inutiles)."""
    if keep_if_same_except and os.path.exists(path):
        try:
            with open(path, encoding="utf-8") as f:
                old = json.load(f)
            a = {k: v for k, v in old.items() if k != keep_if_same_except}
            b = {k: v for k, v in data.items() if k != keep_if_same_except}
            if a == b:
                return False
        except (ValueError, OSError):
            pass
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, separators=(",", ":"))
    return True


# ---------------------------------------------------------------- modele
def nb_sf(k, mu, var):
    """P(X >= k) pour une binomiale negative de moyenne mu et variance var (Poisson si var <= mu)."""
    if k <= 0:
        return 1.0
    if mu <= 0:
        return 0.0
    if var <= mu * 1.0001:
        cdf = sum(math.exp(-mu + i * math.log(mu) - math.lgamma(i + 1)) for i in range(k))
        return max(0.0, 1 - cdf)
    r = mu * mu / (var - mu)
    p = r / (r + mu)
    cdf = 0.0
    for i in range(k):
        cdf += math.exp(math.lgamma(i + r) - math.lgamma(r) - math.lgamma(i + 1)
                        + r * math.log(p) + i * math.log(1 - p))
    return max(0.0, 1 - cdf)


def pp_level(pt, tt, avg):
    """(temps de PP habituel, temps de PP recent) en secondes par match, ou None s'il manque des donnees.
    pt, tt : PP joue par le joueur et par son equipe, du plus recent au plus ancien (None = feuille absente)."""
    ok = [(i, a, b) for i, (a, b) in enumerate(zip(pt, tt)) if a is not None and b]
    if len(ok) < 3 or not avg:
        return None
    w = [0.5 ** (i / PP_HL) for i, _, _ in ok]
    return (avg * sum(a for _, a, _ in ok) / sum(b for _, _, b in ok),
            avg * sum(g * a for g, (_, a, _) in zip(w, ok)) / sum(g * b for g, (_, _, b) in zip(w, ok)))


def base_expectation(shots, tois=None, rate_last10=None, pos_rate=None, pos=None, pq=None):
    """Tirs attendus avant ajustements adversaire/fatigue (listes du plus recent au plus ancien).
    pos_rate : tirs par seconde moyens du poste ; None = ancien calcul simple (reference du controle).
    pq : temps de power play habituel et recent (voir pp_level)."""
    n = len(shots)
    ms = sum(shots) / n
    m10 = sum(shots[:10]) / len(shots[:10])
    info = {"toiSeason": None, "toiRecent": None, "toiExp": None, "toiRatio": None}
    if not tois or len(tois) != n or any(t is None or t <= 0 for t in tois):
        return W_SEASON * ms + W_LAST10 * m10, info
    season_toi = sum(tois) / n
    rate_s = sum(shots) / sum(tois)
    rate_10 = sum(shots[:10]) / sum(tois[:10])
    w10 = RATE_LAST10 if rate_last10 is None else rate_last10
    rate = (1 - w10) * rate_s + w10 * rate_10
    recent = [t for t in tois[:5] if t >= TOI_MIN_SHARE * season_toi] or tois[:5]
    toi_recent = sum(recent) / len(recent)
    toi_exp = TOI_RECENT * toi_recent + (1 - TOI_RECENT) * season_toi
    if pos_rate is not None:
        pp = CFPP["D" if pos == "D" else "F"]
        prior = adj = 1
        if pq:
            prior = math.exp(pp["u"] * (pq[0] / season_toi - pp["x"]))
            adj = math.exp(pp["c"] + pp["v"] * (pq[1] - pq[0]) / season_toi)
        gs = [0.5 ** (i / CF["HL"]) for i in range(n)]
        xt = CF["K"] * season_toi
        xs = xt * pos_rate * prior * (season_toi / 1000) ** (CF["bD"] if pos == "D" else CF["bF"])
        r_s = (sum(g * x for g, x in zip(gs, shots)) + xs) / (sum(g * t for g, t in zip(gs, tois)) + xt)
        r_10 = (sum(shots[:10]) + xs) / (sum(tois[:10]) + xt)
        near = [(0.5 ** (i / CF["HT"]), t) for i, t in enumerate(tois) if t >= TOI_MIN_SHARE * season_toi]
        t_near = sum(g * t for g, t in near) / sum(g for g, _ in near)
        rate = adj * math.exp(CF["c"]) * ((1 - w10) * r_s + w10 * r_10)
        toi_exp = season_toi * (CF["al"] * t_near / season_toi + 1 - CF["al"]) ** CF["be"]
    info = {"toiSeason": round(season_toi), "toiRecent": round(toi_recent),
            "toiExp": round(toi_exp), "toiRatio": round(toi_recent / season_toi, 3)}
    return rate * toi_exp, info


def player_model(shots, opp_factor, tired, tois=None, pos_rate=None, pos=None, home=None, gp=35, pq=None):
    n = len(shots)
    ms = sum(shots) / n
    last10 = shots[:10]
    m10 = sum(last10) / len(last10)
    base, toi_info = base_expectation(shots, tois, pos_rate=pos_rate, pos=pos, pq=pq)
    opp = (1 + (opp_factor - 1) * gp / (gp + CF["Ko"])) ** CF["go"]
    side = 0 if home is None else (CF["h"] if home else -CF["h"])
    mu = base * opp * math.exp(side + (CF["f"] if tired else 0))
    v = mu * CF["R"]
    lines = []
    for k in range(1, MAX_LINE + 1):
        emp = sum(x >= k for x in shots) / n
        p = nb_sf(k, mu, v)
        lines.append({"k": k, "p": round(p, 4), "fair": round(1 / p, 2) if p > 0.001 else None,
                      "l5": sum(x >= k for x in shots[:5]), "l10": sum(x >= k for x in last10),
                      "season": round(emp, 3)})
    return {"mu": round(mu, 2), "avg": round(ms, 2), "avg10": round(m10, 2), "gp": n,
            **toi_info, "lines": lines}


class Backtest:
    """Compare, sur les matchs deja joues, la prediction sans et avec le temps de jeu."""

    def __init__(self):
        self.n = 0
        self.se = {"base": 0.0, "toi": 0.0, "forme": 0.0, "mixte": 0.0}

    def add(self, shots, tois, pos_rate=None, pos=None, pp=None):
        if not tois or any(t is None or t <= 0 for t in tois):
            return
        s, t = shots[::-1], tois[::-1]  # ordre chronologique
        for i in range(15, len(s)):
            past_s, past_t = s[:i][::-1], t[:i][::-1]
            pq = pp_level(pp[0][-i:], pp[1][-i:], pp[2]) if pp else None
            b, _ = base_expectation(past_s)
            bt, _ = base_expectation(past_s, past_t, pos_rate=pos_rate, pos=pos, pq=pq)
            bf, _ = base_expectation(past_s, past_t, rate_last10=FORM_WEIGHT, pos_rate=pos_rate, pos=pos, pq=pq)
            self.se["forme"] += (bf - s[i]) ** 2
            bm, _ = base_expectation(past_s, past_t, rate_last10=MIX_WEIGHT, pos_rate=pos_rate, pos=pos, pq=pq)
            self.se["mixte"] += (bm - s[i]) ** 2
            self.se["base"] += (b - s[i]) ** 2
            self.se["toi"] += (bt - s[i]) ** 2
            self.n += 1

    def result(self):
        if not self.n:
            return None
        return {"games": self.n, "errBase": round(self.se["base"] / self.n, 4),
                "errToi": round(self.se["toi"] / self.n, 4),
                "errForme": round(self.se["forme"] / self.n, 4),
                "errMixte": round(self.se["mixte"] / self.n, 4)}


# ---------------------------------------------------------------- power play
def report(kind, gid):
    """Feuille de match officielle de NHL.com : ES = temps de jeu par situation, PL = deroule avec les joueurs sur la glace."""
    y = int(gid) // 1000000
    req = urllib.request.Request(f"{REPORTS}/{y}{y + 1}/{kind}{int(gid) % 1000000:06d}.HTM",
                                 headers={"User-Agent": "nhl-tirs-cadres/2.0"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return r.read().decode("latin-1")


def pp_times(page):
    """[visiteur, domicile] : {numero: secondes jouees en power play}"""
    out, side = [{}, {}], -1
    for row in re.findall(r"(?is)<tr[^>]*>(.*?)</tr>", page):
        c = [re.sub(r"<[^>]+>|&nbsp;", "", x).strip() for x in re.findall(r"(?is)<td[^>]*>(.*?)</td>", row)]
        if c[1:4] == ["G", "A", "P"]:
            side += 1
        elif (side in (0, 1) and len(c) > 14 and c[0].isdigit() and c[1] in ("C", "L", "R", "D")
              and toi_sec(c[9]) is not None):
            out[side][int(c[0])] = toi_sec(c[12]) or 0
    return out


def pp_fives(page):
    """[visiteur, domicile] : {(5 numeros): nombre d'actions ou ces 5 joueurs etaient ensemble en power play}"""
    out = [{}, {}]
    for row in re.split(r'<tr id="PL-\d+"', page)[1:]:
        if not re.search(r">\s*(PP|SH)\s*</td>", row):
            continue
        cells = re.split(r'<td class="[^"]*">\s*(?=<table)', row)[1:3]
        ice = [tuple(sorted(int(n) for pos, n in re.findall(r'title="(\w+)[^"]*">\s*(\d+)\s*</font>', c)
                            if pos != "Goalie")) for c in cells]
        if len(ice) == 2:
            for i in (0, 1):
                if len(ice[i]) == 5 and len(ice[1 - i]) in (3, 4):
                    out[i][ice[i]] = out[i].get(ice[i], 0) + 1
    return out


def load_pp():
    try:
        with open(PP_OUT, encoding="utf-8") as f:
            return json.load(f)
    except (ValueError, OSError):
        return {}


def update_pp(gids):
    """Complete docs/pp.json avec les matchs manquants :
    {id du match: {d: date, t: {equipe: {p: {joueur: secondes de PP}, u: [[5 joueurs, nombre d'actions]]}}}}"""
    data = {k: v for k, v in load_pp().items() if k in gids}
    fails = 0
    for gid in sorted(gids - set(data)):
        if fails >= 10:   # NHL.com indisponible : on reessaiera a la prochaine mise a jour
            break
        try:
            bx = fetch(f"/gamecenter/{gid}/boxscore")
            if bx.get("gameState") not in FINISHED:
                continue
            times, fives = pp_times(report("ES", gid)), pp_fives(report("PL", gid))
            teams = {}
            for i, key in enumerate(("awayTeam", "homeTeam")):
                grp = bx["playerByGameStats"][key]
                ids = {x["sweaterNumber"]: x["playerId"] for x in grp["forwards"] + grp["defense"]}
                teams[bx[key]["abbrev"]] = {
                    "p": {str(ids[n]): t for n, t in times[i].items() if n in ids},
                    "u": [[[ids[n] for n in five], c] for five, c in fives[i].items() if all(n in ids for n in five)]}
            if all(len(t["p"]) >= 15 for t in teams.values()):
                data[gid] = {"d": bx.get("gameDate"), "t": teams}
        except Exception as e:  # noqa: BLE001
            # le power play ne doit jamais bloquer les stats
            fails += 1
            print(f"Power play indisponible ({gid}) : {e}", file=sys.stderr)
        time.sleep(PAUSE)
    data = dict(sorted(data.items()))
    with open(PP_OUT, "w", encoding="utf-8") as f:   # un match par ligne
        f.write("{" + ",\n".join(f'"{k}":{json.dumps(v, separators=(",", ":"))}' for k, v in data.items()) + "}\n")
    return data


def pp_history(pp):
    """{equipe: [match du plus recent au plus ancien]}"""
    out = {}
    for _, g in sorted(pp.items(), key=lambda x: (x[1]["d"] or "", x[0]), reverse=True):
        for abbr, t in g["t"].items():
            out.setdefault(abbr, []).append({"p": {int(k): v for k, v in t["p"].items()}, "u": t["u"]})
    return out


def pp_units(hist, avail=None):
    """Les deux unites probables, [[1re], [2e]], parmi les joueurs disponibles (sinon ceux du dernier match).
    Les 10 joueurs qui ont la plus grosse part du power play recent, separes selon qui joue avec qui."""
    if not hist:
        return None
    last = hist[:PP_GAMES]
    avail = set(avail or last[0]["p"])
    share, pairs = {}, {}
    for p in avail:
        mine = last if any(p in g["p"] for g in last) else [g for g in hist if p in g["p"]][:PP_GAMES]   # de retour
        played = [(PP_DECAY ** i, g["p"][p], sum(g["p"].values()) / 5) for i, g in enumerate(mine) if p in g["p"]]
        num = sum(w * a for w, a, _ in played)
        if num > 0:
            share[p] = num / (sum(w * b for w, _, b in played) + 60)
        if mine is not last:   # ses liens comptent double, pour qu'il reprenne la place de son remplacant
            for i, g in enumerate(mine):
                for five, c in g["u"]:
                    for q in five if p in five else ():
                        if q != p:
                            pairs[frozenset((p, q))] = pairs.get(frozenset((p, q)), 0) + 2 * PP_DECAY ** i * c
    for i, g in enumerate(last):
        for five, c in g["u"]:
            for q in itertools.combinations(five, 2):
                pairs[frozenset(q)] = pairs.get(frozenset(q), 0) + PP_DECAY ** i * c
    top = sorted(share, key=lambda p: (-share[p], p))[:10]
    if len(top) < 10:
        return [top[:5], top[5:]] if len(top) >= 5 else None
    best = None
    for four in itertools.combinations(top[1:], 4):
        one = (top[0],) + four
        two = tuple(p for p in top if p not in one)
        v = sum(pairs.get(frozenset(q), 0) for u in (one, two) for q in itertools.combinations(u, 2))
        v += 0.001 * sum(share[p] for p in one)
        if best is None or v > best[0]:
            best = (v, one, two)
    return [list(u) for u in sorted(best[1:], key=lambda u: -sum(share[p] for p in u))]


def pp_tonight(days, lu, old):
    """{id du match: {h: unites, a: unites}} des matchs non termines ; fige au debut du match."""
    hist, out = pp_history(load_pp()), {}
    for games in days.values():
        for g in games:
            key = str(g["id"])
            if g["state"] in FINISHED:
                continue
            if g["state"] != "FUT" and key in old:
                out[key] = old[key]
                continue
            both = {}
            for side, abbr in (("h", g["home"]), ("a", g["away"])):
                h, l = hist.get(abbr), (lu.get(key) or {}).get(side) or {}
                if not h:
                    continue
                avail = set(l.get("in") or [])
                if len(avail) < 18:   # composition inconnue ou incomplete : dernier match, sans les absents annonces
                    avail |= set(h[0]["p"])
                    avail -= set(l.get("out") or []) | {x[0] for x in l.get("inj") or []}
                u = pp_units(h, avail)
                if u:
                    both[side] = u
            if both:
                out[key] = both
    return out


# ---------------------------------------------------------------- lignes annoncees avant les matchs
def slug(name):
    s = unicodedata.normalize("NFD", name).encode("ascii", "ignore").decode().lower().replace(".", "")
    return re.sub(r"[^a-z0-9]+", "-", s).strip("-")


def line_ids(team, find):
    """{F: [4 lignes], D: [3 paires ou plus]} en identifiants (None = nom non reconnu), ou None si la liste est inhabituelle.
    find(nom, poste) -> identifiant."""
    out = {"F": [], "D": []}
    for k, names in team["lines"]:
        out[k].append([find(n, k) for n in names])
    return out if len(out["F"]) == 4 and len(out["D"]) >= 3 else None


def load_lines():
    try:
        with open(LINES_OUT, encoding="utf-8") as f:
            return json.load(f)
    except (ValueError, OSError):
        return {}


def update_lines(gids, full_names, today):
    """Complete docs/lines.json avec l'article d'avant-match de NHL.com de chaque match manquant :
    {id du match: {d: date, t: {equipe: {F: [[ids]], D: [[ids]]}}}}. Sans article au bout de 3 jours, t reste vide."""
    data = {k: v for k, v in load_lines().items() if k in gids}
    fails = 0
    for gid in sorted(gids - set(data)):
        if fails >= 10:
            break
        try:
            bx = fetch(f"/gamecenter/{gid}/boxscore")
            if bx.get("gameState") not in FINISHED:
                continue
            d, teams = datetime.fromisoformat(bx["gameDate"]).date(), {}
            away, home = (full_names[bx[k]["abbrev"]] for k in ("awayTeam", "homeTeam"))
            try:
                found = parse_lineups(fetch_text(
                    f"{PREVIEWS}/{slug(away)}-{slug(home)}-game-preview-{d.strftime('%B').lower()}-{d.day}-{d.year}"))
            except urllib.error.HTTPError as e:
                if e.code != 404:
                    raise
                found = []
            for key, t in zip(("awayTeam", "homeTeam"), found if len(found) == 2 else []):
                ros = ({}, {}, {})   # joueurs de la feuille de match : « J. Boqvist »
                for grp, k in (("forwards", "F"), ("defense", "D")):
                    for x in bx["playerByGameStats"][key][grp]:
                        w = name_of(x.get("name")).split()
                        ros[1].setdefault(norm("".join(w[1:])) + norm(w[0])[:1], []).append(x["playerId"])
                        ros[2][x["playerId"]] = k
                ln = line_ids(t, lambda n, k: find_id(ros, n, k))
                if ln:
                    teams[bx[key]["abbrev"]] = ln
            if teams or (today - d).days > 3:
                data[gid] = {"d": bx["gameDate"], "t": teams}
        except Exception as e:  # noqa: BLE001
            # les lignes ne doivent jamais bloquer les stats
            fails += 1
            print(f"Lignes indisponibles ({gid}) : {e}", file=sys.stderr)
        time.sleep(PAUSE)
    data = dict(sorted(data.items()))
    with open(LINES_OUT, "w", encoding="utf-8") as f:   # un match par ligne
        f.write("{" + ",\n".join(f'"{k}":{json.dumps(v, separators=(",", ":"))}' for k, v in data.items()) + "}\n")
    return data


def line_ref(pid, log, tois, lines):
    """[role habituel, derniere ligne, poste] : moyenne du logarithme du temps de jeu type de ses lignes annoncees, lissee
    comme le temps de jeu prevu (demi-vie de 3 matchs + saison). log = [(id du match, equipe)] du plus recent au plus ancien."""
    if not tois or any(not t for t in tois):
        return None
    avg, seen = sum(tois) / len(tois), []
    for i, ((gid, abbr), toi) in enumerate(zip(log, tois)):
        ln = lines.get(gid, {}).get("t", {}).get(abbr)
        if ln and toi >= TOI_MIN_SHARE * avg:
            seen += [(i, k, r) for k in "FD" for r, ids in enumerate(ln[k]) if pid in ids][:1]
    seen = [x for x in seen if x[1] == seen[0][1]]
    if len(seen) < LINE_MIN:
        return None
    v = [math.log(LINE_TOI[k][min(r, 3)]) for _, k, r in seen]
    w = [0.5 ** (i / CF["HT"]) for i, _, _ in seen]
    ref = CF["al"] * sum(a * b for a, b in zip(w, v)) / sum(w) + (1 - CF["al"]) * sum(v) / len(v)
    return [round(ref, 3), seen[0][2], seen[0][1]]


# ---------------------------------------------------------------- stats des joueurs
def update_players(now):
    standings = fetch("/standings/now")["standings"]
    teams = {t["teamAbbrev"]["default"]: t for t in standings}
    season = standings[0].get("seasonId") if standings else None
    sa = {}
    for abbr, t in teams.items():
        cs = fetch(f"/club-stats/{abbr}/now")
        total = sum(g.get("shotsAgainst") or 0 for g in cs.get("goalies", []))
        sa[abbr] = total / (t.get("gamesPlayed") or 1)
        time.sleep(PAUSE)
    league = sum(sa.values()) / len(sa)
    rank = {a: i + 1 for i, (a, _) in enumerate(sorted(sa.items(), key=lambda x: -x[1]))}
    # buts concedes par match : adversaire des calculs buteur, passeur et decisif
    ga = {a: (t.get("goalAgainst") or 0) / (t.get("gamesPlayed") or 1) for a, t in teams.items()}
    league_ga = sum(ga.values()) / len(ga)
    ga_rank = {a: i + 1 for i, (a, _) in enumerate(sorted(ga.items(), key=lambda x: -x[1]))}

    players, rosters, backtest, logs = {}, {}, Backtest(), {}
    for abbr in sorted(teams):
        roster = fetch(f"/roster/{abbr}/current")
        rosters[abbr] = []
        for pl in roster.get("forwards", []) + roster.get("defensemen", []):
            pid = pl["id"]
            try:
                rep = fetch(f"/player/{pid}/game-log/now")
                # un joueur qui n'a pas encore joue cette saison renvoie la saison derniere : on l'ignore
                log = rep.get("gameLog", []) if not season or rep.get("seasonId") == season else []
            except RuntimeError as e:
                print(e, file=sys.stderr)
                continue
            time.sleep(PAUSE)
            shots = [x.get("shots", 0) or 0 for x in log]  # du plus recent au plus ancien
            tois = [toi_sec(x.get("toi")) for x in log]
            goals = [x.get("goals", 0) or 0 for x in log]
            assists = [x.get("assists", 0) or 0 for x in log]
            if len(shots) < MIN_GAMES:
                continue
            players[str(pid)] = {
                "n": f"{name_of(pl.get('firstName'))} {name_of(pl.get('lastName'))}".strip(),
                "t": abbr,
                "pos": pl.get("positionCode"),
                "num": pl.get("sweaterNumber"),
                "s": shots,
                "m": tois if all(t for t in tois) else None,
                "g": goals,      # buts, passes, puis total de points en superiorite numerique
                "a": assists,
                "pp": sum(x.get("powerPlayPoints", 0) or 0 for x in log),
                "d": [x.get("gameDate") for x in log[:10]],
                "o": [x.get("opponentAbbrev") for x in log[:10]],
            }
            rosters[abbr].append(pid)
            logs[str(pid)] = [(str(x.get("gameId")), x.get("teamAbbrev")) for x in log]
        time.sleep(PAUSE)

    # power play : temps joue par le joueur et par son equipe a chaque match
    pp = update_pp({gid for x in logs.values() for gid, _ in x})
    team_pp = {(gid, a): sum(t["p"].values()) / 5 for gid, g in pp.items() for a, t in g["t"].items()}
    pp_avg = sum(team_pp.values()) / len(team_pp) if team_pp else 0
    pp_lists = {}
    for pid, x in logs.items():
        pt = [pp[gid]["t"].get(a, {}).get("p", {}).get(pid) if gid in pp else None for gid, a in x]
        pp_lists[pid] = (pt, [team_pp.get(k) for k in x], pp_avg)
        q = pp_level(*pp_lists[pid])
        if q:
            players[pid]["pq"] = [round(v) for v in q]   # secondes de PP par match : saison, derniers matchs

    # lignes annoncees avant chaque match : role habituel de chaque joueur
    lines = update_lines({gid for x in logs.values() for gid, _ in x},
                         {a: name_of(t.get("teamName")) for a, t in teams.items()}, us_today(now))
    for pid, x in logs.items():
        ln = line_ref(int(pid), x, players[pid]["m"], lines)
        if ln:
            players[pid]["ln"] = ln

    # rythme moyen par poste (defenseurs / attaquants), puis controle automatique des modeles
    tot = {True: [0, 0], False: [0, 0]}
    for p in players.values():
        if p["m"]:
            tot[p["pos"] == "D"][0] += sum(p["s"])
            tot[p["pos"] == "D"][1] += sum(p["m"])
    for pid, p in players.items():
        a, b = tot[p["pos"] == "D"]
        backtest.add(p["s"], p["m"], a / b if b else None, p["pos"], pp_lists[pid])

    data = {
        "updated": now.isoformat(timespec="seconds"),
        "league": {"shotsAgainstAvg": round(league, 2), "goalsAgainstAvg": round(league_ga, 2)},
        "defenses": [{"team": a, "shotsAgainst": round(v, 2), "rank": rank[a], "factor": round(v / league, 3),
                      "goalsAgainst": round(ga[a], 2), "gaRank": ga_rank[a],
                      "gaFactor": round(ga[a] / league_ga, 3) if league_ga else 1}
                     for a, v in sorted(sa.items(), key=lambda x: -x[1])],
        "model": {"season": W_SEASON, "last10": W_LAST10, "rateLast10": RATE_LAST10, "toiRecent": TOI_RECENT,
                  "toiMinShare": TOI_MIN_SHARE, "fatigue": FATIGUE, "empirical": EMP_WEIGHT,
                  "minGames": MIN_GAMES, "maxLine": MAX_LINE},
        "backtest": backtest.result(),
        "rosters": rosters,
        "players": players,
    }
    write_json(PLAYERS_OUT, data)
    print(f"{len(players)} joueurs, {len(rosters)} equipes -> {PLAYERS_OUT}")


# ---------------------------------------------------------------- calendrier et resultats
def compact_game(g, date):
    # Pas de suivi en direct : un match en cours est simplement « LIVE » (sans score), et le score
    # n'apparait qu'a la fin. Ainsi live.json ne change (et le site ne se met a jour) qu'au debut et a la fin des matchs.
    st = g.get("gameState")
    st = {"PRE": "FUT", "CRIT": "LIVE"}.get(st, st)
    done = st in FINISHED
    return {"id": g["id"], "date": date, "start": g.get("startTimeUTC"), "state": st,
            "home": g["homeTeam"]["abbrev"], "away": g["awayTeam"]["abbrev"],
            "hs": g["homeTeam"].get("score") if done else None, "as": g["awayTeam"].get("score") if done else None}


def boxscore(gid):
    """Tirs cadres de chaque joueur : [id, numero, poste, nom, tirs cadres, buts, passes, temps de jeu (s), power play (s)]."""
    bx = fetch(f"/gamecenter/{gid}/boxscore")
    pbs = bx.get("playerByGameStats", {})
    try:
        times = pp_times(report("ES", gid))
    except Exception as e:  # noqa: BLE001
        times = [{}, {}]
        print(f"Power play indisponible ({gid}) : {e}", file=sys.stderr)
    has_pp = all(len(t) >= 15 for t in times)

    def side(key):
        pp = times[0 if key == "awayTeam" else 1]
        out = []
        for grp in ("forwards", "defense"):
            for x in pbs.get(key, {}).get(grp, []):
                sog = x.get("sog", x.get("shots"))
                out.append([x.get("playerId"), x.get("sweaterNumber"), x.get("position"), name_of(x.get("name")),
                            sog if sog is not None else 0, x.get("goals", 0), x.get("assists", 0), toi_sec(x.get("toi"))]
                           + ([pp.get(x.get("sweaterNumber"), 0)] if has_pp else []))
        out.sort(key=lambda r: (-(r[4] or 0), -(r[7] or 0)))
        return out

    per = bx.get("periodDescriptor") or {}
    clock = bx.get("clock") or {}
    return {"s": bx.get("gameState"), "pp": int(has_pp), "hs": bx.get("homeTeam", {}).get("score"), "as": bx.get("awayTeam", {}).get("score"),
            "hg": bx.get("homeTeam", {}).get("sog"), "ag": bx.get("awayTeam", {}).get("sog"),
            "per": per.get("number"), "pt": per.get("periodType"), "clk": clock.get("timeRemaining"),
            "inter": clock.get("inIntermission"), "h": side("homeTeam"), "a": side("awayTeam")}


# ---------------------------------------------------------------- compositions du soir
def norm(s):
    s = unicodedata.normalize("NFD", s or "")
    return re.sub(r"[^a-z]", "", "".join(c for c in s if not unicodedata.combining(c)).lower())


def page_lines(page):
    """Texte visible de la page, une ligne par bloc."""
    page = re.sub(r"(?is)<(script|style|noscript|svg)\b.*?</\1>", " ", page)
    page = re.sub(r"(?i)<br\s*/?>|</?(p|div|li|ul|ol|h[1-6]|section|article|tr|td|table)\b[^>]*>", "\n", page)
    text = htmllib.unescape(re.sub(r"<[^>]+>", "", page)).replace("\xa0", " ")
    return [x for x in (re.sub(r"\s+", " ", y).strip() for y in text.split("\n")) if x]


def split_names(txt):
    """'A B (upper body), C D' -> [('A B', 'upper body'), ('C D', '')]"""
    out = []
    for x in re.split(r",\s*(?![^()]*\))", txt):
        m = re.match(r"\s*([^()]+?)\s*(?:\(([^)]*)\))?\s*\.?\s*$", x)
        if m and norm(m.group(1)) not in ("", "none"):
            out.append((m.group(1), (m.group(2) or "").strip()))
    return out


def parse_lineups(page):
    """Page « Projected lineups » de NHL.com -> [{team, skaters, goalies, scratched, injured}] dans l'ordre de la page."""
    teams, cur, mode = [], None, None
    for x in page_lines(page):
        m = re.match(r"(.{3,40}?) projected lineup$", x, re.I)
        if m:
            cur = {"team": m.group(1), "skaters": [], "lines": [], "goalies": [], "scratched": [], "injured": []}
            teams.append(cur)
            mode = "lines"
            continue
        if cur is None:
            continue
        m = re.match(r"(Scratched|Injured|Suspended|Status report)\s*:?\s*(.*)$", x, re.I)
        if m:
            mode = m.group(1).lower()
            if mode == "status report":
                cur = None
                continue
            x = m.group(2)
        if mode == "lines":
            names = [n.strip() for n in re.split(r"\s*(?:--|\u2013|\u2014)\s*", x) if n.strip()]
            if len(names) > 1:
                k = "D" if len(names) == 2 and len(cur["skaters"]) >= 11 else "F"
                cur["skaters"] += [(n, k) for n in names]
                cur["lines"].append((k, names))
            elif len(cur["skaters"]) >= 17 and len(cur["goalies"]) < 4 and len(x) < 40:
                cur["goalies"].append(x)
        elif x:
            cur["scratched" if mode == "scratched" else "injured"] += split_names(x)
            mode = "end"   # une seule ligne par rubrique
    return teams


def page_date(page):
    """Date de derniere mise a jour (ou de publication) de l'article, a l'heure de New York."""
    ds = re.findall(r'"date(?:Modified|Published)"\s*:\s*"([^"]+)"', page)
    out = []
    for d in ds:
        try:
            t = datetime.fromisoformat(d.replace("Z", "+00:00"))
            out.append(us_today(t if t.tzinfo else t.replace(tzinfo=timezone.utc)))
        except ValueError:
            pass
    return max(out) if out else None


def roster_ids(abbr):
    r = fetch(f"/roster/{abbr}/current")
    full, short, pos = {}, {}, {}
    for grp, k in (("forwards", "F"), ("defensemen", "D"), ("goalies", "G")):
        for p in r.get(grp, []):
            f, l = name_of(p.get("firstName")), name_of(p.get("lastName"))
            full.setdefault(norm(f + l), []).append(p["id"])
            short.setdefault(norm(l) + norm(f)[:1], []).append(p["id"])
            pos[p["id"]] = k
    return full, short, pos


def find_id(ros, name, want=None, used=()):
    """Joueur portant ce nom ; deux homonymes (Elias Pettersson a Vancouver) : le bon poste, sinon celui qui n'est pas deja pris."""
    full, short, pos = ros
    w = name.split()
    c = full.get(norm(name)) or (short.get(norm("".join(w[1:])) + norm(w[0])[:1], []) if len(w) > 1 else [])
    if len(c) > 1:
        c = [i for i in c if (want is None or pos[i] == want) and i not in used]
    return c[0] if len(c) == 1 else None


def team_lineup(p, abbr):
    """in = joueurs de champ alignes, out = laisses de cote, inj = [id, blessure], g = gardien, x = noms non reconnus ou ecrits deux fois
    (le site ne declare alors absent aucun joueur manquant), ln = lignes d'attaque et paires de defense."""
    ros = roster_ids(abbr)
    ids = [find_id(ros, n, k) for n, k in p["skaters"]]
    goalies = []
    for n in p["goalies"]:   # un 7e defenseur est ecrit seul sur sa ligne, comme un gardien
        i = find_id(ros, n)
        if i and ros[2][i] != "G":
            ids.append(i)
        else:
            goalies.append(n)
    return {"c": 0, "ln": line_ids(p, lambda n, k: find_id(ros, n, k)), "in": sorted({i for i in ids if i}), "x": len(ids) - len({i for i in ids if i}),
            "out": sorted(i for i in (find_id(ros, n, None, ids) for n, _ in p["scratched"]) if i),
            "inj": [[i, why] for i, why in ((find_id(ros, n, None, ids), w) for n, w in p["injured"]) if i],
            "g": goalies[0] if goalies else None}


def official(lu, scratches, dressed, now):
    """Complete une composition probable avec les absents officiels (et la liste des joueurs alignes si elle existe).
    ch = changements par rapport a la composition probable : [entrants, sortants] ; t = heure du passage a l'officiel."""
    lu = dict(lu or {"in": [], "x": 0, "out": [], "inj": [], "g": None})
    lu["pr"] = dict(lu)   # composition probable, gardee pour refaire le calcul si la liste officielle change
    was_in, was_out, lu0_x = set(lu["in"]), set(lu["out"]), lu["x"]
    if dressed:
        lu["in"], lu["x"] = sorted(dressed), 0
    elif was_in:   # un remplacant annonce qui n'est pas dans la liste officielle joue
        lu["in"] = sorted((was_in | was_out) - set(scratches))
    lu["out"] = sorted(scratches)
    lu["inj"] = [x for x in lu["inj"] if x[0] not in lu["in"]]
    if was_in:
        new = set(lu["in"])
        lu["ch"] = [[] if lu0_x else sorted(new - was_in), sorted(was_in - new)]
    lu["c"], lu["t"] = 1, now.isoformat(timespec="seconds")
    return lu


def soon(g, now, minutes):
    """Match du jour qui commence dans moins de « minutes » (et pas encore commence)."""
    if g["state"] != "FUT" or not g["start"]:
        return False
    left = datetime.fromisoformat(g["start"].replace("Z", "+00:00")) - now
    return timedelta(0) <= left <= timedelta(minutes=minutes)


def lineups(now, days, names, old):
    """({id du match: {h: compo, a: compo}} pour les matchs non termines, True si toutes les sources ont repondu).
    old = compositions deja connues."""
    ok = True
    today = us_today(now).isoformat()
    games = [g for gs in days.values() for g in gs if g["state"] not in FINISHED]
    out = {str(g["id"]): dict(old[str(g["id"])]) for g in games if str(g["id"]) in old}
    todays = [g for g in games if g["date"] == today and g["state"] == "FUT"]
    try:
        page = fetch_text(LINEUPS_URL) if todays else ""
        found = parse_lineups(page)
        if found and page_date(page) not in (None, us_today(now)):
            found = []   # page de la veille
        for a, b in zip(found, found[1:]):   # les deux equipes d'un match se suivent : exterieur puis domicile
            for g in todays:
                if norm(a["team"]) == norm(names.get(g["away"])) and norm(b["team"]) == norm(names.get(g["home"])):
                    cur = out.setdefault(str(g["id"]), {})
                    for side, p, abbr in (("a", a, g["away"]), ("h", b, g["home"])):
                        if len(p["skaters"]) >= 17 and (not cur.get(side, {}).get("c") or "pr" not in cur[side]):
                            cur[side] = team_lineup(p, abbr)
                            time.sleep(PAUSE)
    except Exception as e:  # noqa: BLE001
        # les compositions ne doivent jamais bloquer les resultats
        ok = False
        print(f"Compositions probables indisponibles : {e}", file=sys.stderr)
    for g in games:
        start = datetime.fromisoformat((g["start"] or "2100-01-01T00:00:00Z").replace("Z", "+00:00"))
        cur = out.get(str(g["id"]), {})
        if start - now > timedelta(hours=3) or (
                g["state"] != "FUT" and cur.get("h", {}).get("c") and cur.get("a", {}).get("c")):
            continue
        try:
            info = fetch(f"/gamecenter/{g['id']}/right-rail").get("gameInfo") or {}
            pbp = fetch(f"/gamecenter/{g['id']}/play-by-play")
            for side, key in (("h", "homeTeam"), ("a", "awayTeam")):
                scr = [p["id"] for p in (info.get(key) or {}).get("scratches") or []]
                tid = (pbp.get(key) or {}).get("id")
                spots = [p for p in pbp.get("rosterSpots") or [] if p.get("teamId") == tid]
                dressed = [p["playerId"] for p in spots if p.get("positionCode") != "G"]
                if len(spots) != 20:   # avant la feuille officielle, l'API liste tout l'effectif
                    dressed = []
                lu = cur.get(side) or {}
                base = lu.get("pr") if lu.get("c") else lu
                if scr or dressed:
                    cur[side] = official(base, scr, dressed, now)
                    if lu.get("c"):
                        cur[side]["t"] = lu["t"]
                elif lu.get("c") and g["state"] == "FUT":   # liste retiree : retour a la probable
                    cur[side] = base or {}
            if cur:
                out[str(g["id"])] = cur
        except Exception as e:  # noqa: BLE001
            ok = False
            print(f"Absents officiels indisponibles ({g['id']}) : {e}", file=sys.stderr)
        time.sleep(PAUSE)
    return {k: v for k, v in out.items() if v}, ok


# ---------------------------------------------------------------- cotes de victoire des equipes
def decimal_odd(v):
    """Cote americaine en cote decimale : '+150' -> 2.5, '-200' -> 1.5 ; None si illisible."""
    try:
        x = float(v)
    except (TypeError, ValueError):
        return None
    if abs(x) < 100:
        return None
    return 1 + (x / 100 if x > 0 else 100 / -x)


def median(xs):
    xs, n = sorted(xs), len(xs)
    return (xs[(n - 1) // 2] + xs[n // 2]) / 2


def team_odds(now, days, old):
    """{id du match: [cote domicile, cote exterieur]}, mediane des sources. Fige au debut du match : la derniere
    cote d'avant-match reste affichee ensuite. L'API ne donne les cotes que le jour meme."""
    games = {str(g["id"]): g for gs in days.values() for g in gs}
    out = {k: v for k, v in old.items() if k in games}
    today = us_today(now)
    for d in (today, today + timedelta(days=1)):
        if not any(soon(g, now, 48 * 60) for g in days.get(d.isoformat(), [])):
            continue
        try:
            found = fetch(f"/score/{d.isoformat()}").get("games") or []
            for g in found:
                key = str(g.get("id"))
                if key not in games or not soon(games[key], now, 48 * 60) or g.get("gameState") not in ("FUT", "PRE"):
                    continue
                h, a = ({o.get("providerId"): decimal_odd(o.get("value")) for o in g[t].get("odds") or []}
                        for t in ("homeTeam", "awayTeam"))
                both = [(h[i], a[i]) for i in ODDS_IDS if h.get(i) and a.get(i) and 1 <= 1 / h[i] + 1 / a[i] <= 1.15]
                if not both:
                    continue
                new = [round(median([x[i] for x in both]), 2) for i in (0, 1)]
                was = out.get(key)   # un mouvement minuscule ne change pas le fichier
                if not was or max(abs(x - y) for x, y in zip(new, was)) >= 0.03:
                    out[key] = new
        except Exception as e:  # noqa: BLE001
            # les cotes ne doivent jamais bloquer les resultats
            print(f"Cotes des equipes indisponibles : {e}", file=sys.stderr)
        time.sleep(PAUSE)
    return out


def update_live(now):
    today = us_today(now)
    first, last = today - timedelta(days=DAYS_BACK), today + timedelta(days=DAYS_AHEAD)
    days, names = {}, {}
    d = first
    while d <= last:
        week = fetch(f"/schedule/{d.isoformat()}").get("gameWeek", [])
        for day in week:
            dd = day.get("date")
            if dd and first.isoformat() <= dd <= last.isoformat():
                days[dd] = [compact_game(g, dd) for g in day.get("games", [])]
                for g in day.get("games", []):
                    for t in (g["homeTeam"], g["awayTeam"]):
                        names[t["abbrev"]] = name_of(t.get("commonName"))
        d += timedelta(days=7)
        time.sleep(PAUSE)

    old_box, old_lu, old_at, old_od, old_pu = {}, {}, None, {}, {}
    if os.path.exists(LIVE_OUT):
        try:
            with open(LIVE_OUT, encoding="utf-8") as f:
                old = json.load(f)
            old_box, old_lu = old.get("box", {}), old.get("lu", {})
            old_at = old.get("luAt")
            old_od = old.get("od") or {}
            old_pu = old.get("pu") or {}
        except (ValueError, OSError):
            pass

    box = {}
    for dd, games in days.items():
        for g in games:
            if g["state"] not in FINISHED:   # feuille de match seulement une fois le match fini
                continue
            key = str(g["id"])
            cached = old_box.get(key)
            if cached and cached.get("s") in FINISHED and g["state"] in FINISHED and cached.get("pp"):
                box[key] = cached
                continue
            try:
                box[key] = boxscore(g["id"])
            except RuntimeError as e:
                print(e, file=sys.stderr)
                if cached:
                    box[key] = cached
            time.sleep(PAUSE)

    # heure du dernier controle des compositions : tenue a jour dans les 2 h 30 avant un match, sinon seulement s'il y a du nouveau
    lu, lu_ok = lineups(now, days, names, old_lu)
    near = any(soon(g, now, 150) for gs in days.values() for g in gs)
    lu_at = now.isoformat(timespec="seconds") if lu_ok and (near or lu != old_lu) else old_at

    try:
        pu = pp_tonight(days, lu, old_pu)
    except Exception as e:  # noqa: BLE001
        pu = old_pu
        print(f"Unites de power play indisponibles : {e}", file=sys.stderr)

    data = {
        "updated": now.isoformat(timespec="seconds"),
        "today": today.isoformat(),
        "days": [{"date": dd, "games": sorted(days[dd], key=lambda g: g["start"] or "")}
                 for dd in sorted(days)],
        "box": box,
        "lu": lu,
        "luAt": lu_at,
        "od": team_odds(now, days, old_od),
        "pu": pu,
    }
    changed = write_json(LIVE_OUT, data, keep_if_same_except="updated")
    n_games = sum(len(x["games"]) for x in data["days"])
    print(f"{len(data['days'])} jours, {n_games} matchs, {len(box)} feuilles de match -> "
          f"{LIVE_OUT}{'' if changed else ' (inchange)'}")


def wait_next(now):
    """Avant les matchs : attend le prochain passage (minutes 5, 15, 25...), ou renvoie False si aucun match ne commence bientot."""
    try:
        with open(LIVE_OUT, encoding="utf-8") as f:
            days = json.load(f).get("days", [])
    except (ValueError, OSError):
        return False
    if not any(soon(g, now, 150) for d in days for g in d["games"]):
        return False
    time.sleep(((5 - now.minute % 10) * 60 - now.second) % 600 or 600)
    return True


# ---------------------------------------------------------------- Google et apercus de liens
def site_url():
    """Adresse du site GitHub Pages, deduite du depot (variable fournie par GitHub Actions)."""
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    if "/" not in repo:
        return None
    owner, name = repo.split("/", 1)
    if name.lower() == f"{owner.lower()}.github.io":
        return f"https://{owner.lower()}.github.io/"
    return f"https://{owner.lower()}.github.io/{name}/"


def write_seo(now):
    """robots.txt, sitemap.xml et adresses absolues pour Google et les apercus de liens."""
    url = site_url()
    if not url:
        return
    with open(os.path.join(DOCS, "robots.txt"), "w", encoding="utf-8") as f:
        f.write(f"User-agent: *\nAllow: /\nSitemap: {url}sitemap.xml\n")
    with open(os.path.join(DOCS, "sitemap.xml"), "w", encoding="utf-8") as f:
        f.write('<?xml version="1.0" encoding="UTF-8"?>\n'
                '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
                f"  <url><loc>{url}</loc><lastmod>{now.date().isoformat()}</lastmod>"
                "<changefreq>hourly</changefreq><priority>1.0</priority></url>\n</urlset>\n")
    page = os.path.join(DOCS, "index.html")
    with open(page, encoding="utf-8") as f:
        html = f.read()
    new = re.sub(r'(<link rel="canonical" href=")[^"]*(")', rf"\g<1>{url}\g<2>", html)
    new = re.sub(r'(<meta property="og:url" content=")[^"]*(")', rf"\g<1>{url}\g<2>", new)
    new = re.sub(r'(<meta (?:property="og:image"|name="twitter:image") content=")[^"]*(")', rf"\g<1>{url}og.png\g<2>", new)
    if new != html:
        with open(page, "w", encoding="utf-8") as f:
            f.write(new)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--mode", choices=["full", "live", "wait"], default="full")
    args = ap.parse_args()
    now = datetime.now(timezone.utc)
    if args.mode == "wait":
        sys.exit(0 if wait_next(now) else 3)
    if args.mode == "full":
        update_players(now)
        write_seo(now)
    update_live(now)


if __name__ == "__main__":
    main()
