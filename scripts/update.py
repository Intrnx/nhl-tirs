#!/usr/bin/env python3
"""Mise a jour des donnees du site « Tirs cadres NHL ».

Deux modes :
  python scripts/update.py --mode full   stats des joueurs (docs/players.json) + calendrier/resultats
  python scripts/update.py --mode live   calendrier sur 11 jours et tirs cadres des matchs termines
                                         ou en cours (docs/live.json)

Source : API publique de la NHL (api-web.nhle.com). Aucune dependance externe.

Modele (calcule dans la page, a partir de players.json) :
  - rythme de tir de la saison (tirs cadres par minute), complete par la saison derniere dont chaque match
    compte moitie moins (PREV_WEIGHT), x temps de jeu attendu
    (60 % moyenne des 5 derniers matchs, 40 % saison) ; sans temps de jeu : 65 % saison, 35 % 10 derniers
  - ajustement adversaire : tirs concedes par match par l'adversaire / moyenne de la ligue
  - fatigue : -5 % si l'equipe a joue la veille
  - loi binomiale negative (dispersion tiree de l'historique du joueur),
    melangee a 25 % avec la frequence reelle de la saison
Ce fichier contient aussi le meme modele en Python : il sert au controle automatique (backtest) et aux tests.
"""
import argparse
import json
import math
import os
import re
import sys
import time
import urllib.request
from datetime import datetime, timedelta, timezone

try:
    from zoneinfo import ZoneInfo
except ImportError:  # Python < 3.9
    ZoneInfo = None

API = "https://api-web.nhle.com/v1"
DOCS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "docs")
PLAYERS_OUT = os.path.join(DOCS, "players.json")
LIVE_OUT = os.path.join(DOCS, "live.json")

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
PREV_WEIGHT = 0.5      # un match de la saison derniere compte moitie moins qu'un match de cette saison
DAYS_BACK, DAYS_AHEAD = 3, 7
FINISHED = ("FINAL", "OFF")
STARTED = ("LIVE", "CRIT", "FINAL", "OFF")
PAUSE = 0.15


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


def prev_totals(log, season):
    """Totaux de la saison derniere : [saison, matchs, tirs, tirs au carre, temps de jeu (s), matchs a 1+, ..., a 6+]."""
    rows = [(x.get("shots", 0) or 0, toi_sec(x.get("toi"))) for x in log]
    rows = [(s, t) for s, t in rows if t]
    return [season, len(rows), sum(s for s, _ in rows), sum(s * s for s, _ in rows), sum(t for _, t in rows)] + [
        sum(s >= k for s, _ in rows) for k in range(1, MAX_LINE + 1)]


def base_expectation(shots, tois=None, rate_last10=None, prev=None):
    """Tirs attendus avant ajustements adversaire/fatigue (listes du plus recent au plus ancien)."""
    n = len(shots)
    pw = PREV_WEIGHT if prev else 0.0
    pg, ps, pt = (prev[1], prev[2], prev[4]) if prev else (0, 0, 0)
    ms = (sum(shots) + pw * ps) / (n + pw * pg)
    m10 = sum(shots[:10]) / len(shots[:10])
    info = {"toiSeason": None, "toiRecent": None, "toiExp": None, "toiRatio": None}
    if not tois or len(tois) != n or any(t is None or t <= 0 for t in tois):
        return W_SEASON * ms + W_LAST10 * m10, info
    season_toi = sum(tois) / n
    rate_s = (sum(shots) + pw * ps) / (sum(tois) + pw * pt)
    rate_10 = sum(shots[:10]) / sum(tois[:10])
    w10 = RATE_LAST10 if rate_last10 is None else rate_last10
    rate = (1 - w10) * rate_s + w10 * rate_10
    recent = [t for t in tois[:5] if t >= TOI_MIN_SHARE * season_toi] or tois[:5]
    toi_recent = sum(recent) / len(recent)
    toi_exp = TOI_RECENT * toi_recent + (1 - TOI_RECENT) * season_toi
    info = {"toiSeason": round(season_toi), "toiRecent": round(toi_recent),
            "toiExp": round(toi_exp), "toiRatio": round(toi_recent / season_toi, 3)}
    return rate * toi_exp, info


def player_model(shots, opp_factor, tired, tois=None, prev=None):
    n = len(shots)
    ms = sum(shots) / n
    last10 = shots[:10]
    m10 = sum(last10) / len(last10)
    pw = PREV_WEIGHT if prev else 0.0
    pv = prev or [0] * (5 + MAX_LINE)
    w = n + pw * pv[1]                       # nombre de matchs, saison derniere comprise
    wm = (sum(shots) + pw * pv[2]) / w
    var = ((sum(x * x for x in shots) + pw * pv[3]) / w - wm * wm) * w / (w - 1) if w > 1 else wm
    base, toi_info = base_expectation(shots, tois, prev=prev)
    mu = base * opp_factor * (FATIGUE if tired else 1.0)
    ratio = max(var / wm, 1.0) if wm > 0 else 1.0
    v = mu * ratio
    lines = []
    for k in range(1, MAX_LINE + 1):
        emp = sum(x >= k for x in shots) / n
        freq = (emp * n + pw * pv[4 + k]) / w
        p = (1 - EMP_WEIGHT) * nb_sf(k, mu, v) + EMP_WEIGHT * freq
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

    def add(self, shots, tois, prev=None):
        if not tois or any(t is None or t <= 0 for t in tois):
            return
        s, t = shots[::-1], tois[::-1]  # ordre chronologique
        for i in range(15, len(s)):
            past_s, past_t = s[:i][::-1], t[:i][::-1]
            b, _ = base_expectation(past_s)
            bt, _ = base_expectation(past_s, past_t, prev=prev)
            bf, _ = base_expectation(past_s, past_t, rate_last10=FORM_WEIGHT, prev=prev)
            self.se["forme"] += (bf - s[i]) ** 2
            bm, _ = base_expectation(past_s, past_t, rate_last10=MIX_WEIGHT, prev=prev)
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


# ---------------------------------------------------------------- stats des joueurs
def update_players(now):
    standings = fetch("/standings/now")["standings"]
    teams = {t["teamAbbrev"]["default"]: t for t in standings}
    sa = {}
    for abbr, t in teams.items():
        cs = fetch(f"/club-stats/{abbr}/now")
        total = sum(g.get("shotsAgainst") or 0 for g in cs.get("goalies", []))
        sa[abbr] = total / (t.get("gamesPlayed") or 1)
        time.sleep(PAUSE)
    league = sum(sa.values()) / len(sa)
    rank = {a: i + 1 for i, (a, _) in enumerate(sorted(sa.items(), key=lambda x: -x[1]))}

    # les totaux de la saison derniere ne bougent plus : on reprend ceux deja publies au lieu de les redemander
    old = {}
    if os.path.exists(PLAYERS_OUT):
        try:
            with open(PLAYERS_OUT, encoding="utf-8") as f:
                old = json.load(f).get("players", {})
        except (ValueError, OSError):
            old = {}

    players, rosters, backtest = {}, {}, Backtest()
    for abbr in sorted(teams):
        roster = fetch(f"/roster/{abbr}/current")
        rosters[abbr] = []
        for pl in roster.get("forwards", []) + roster.get("defensemen", []):
            pid = pl["id"]
            try:
                cur = fetch(f"/player/{pid}/game-log/now")
                log = cur.get("gameLog", [])
            except RuntimeError as e:
                print(e, file=sys.stderr)
                continue
            time.sleep(PAUSE)
            shots = [x.get("shots", 0) or 0 for x in log]  # du plus recent au plus ancien
            tois = [toi_sec(x.get("toi")) for x in log]
            if len(shots) < MIN_GAMES:
                continue
            prev = None
            if cur.get("seasonId"):
                last_season = int(cur["seasonId"]) - 10001   # 20262027 -> 20252026
                prev = old.get(str(pid), {}).get("p")
                if not prev or prev[0] != last_season:
                    try:
                        prev = prev_totals(fetch(f"/player/{pid}/game-log/{last_season}/2").get("gameLog", []), last_season)
                    except RuntimeError as e:
                        print(e, file=sys.stderr)
                        prev = None
                    time.sleep(PAUSE)
            backtest.add(shots, tois, prev)
            players[str(pid)] = {
                "n": f"{name_of(pl.get('firstName'))} {name_of(pl.get('lastName'))}".strip(),
                "t": abbr,
                "pos": pl.get("positionCode"),
                "num": pl.get("sweaterNumber"),
                "s": shots,
                "m": tois if all(t for t in tois) else None,
                "d": [x.get("gameDate") for x in log[:10]],
                "o": [x.get("opponentAbbrev") for x in log[:10]],
                "p": prev,
            }
            rosters[abbr].append(pid)
        time.sleep(PAUSE)

    data = {
        "updated": now.isoformat(timespec="seconds"),
        "league": {"shotsAgainstAvg": round(league, 2)},
        "defenses": [{"team": a, "shotsAgainst": round(v, 2), "rank": rank[a], "factor": round(v / league, 3)}
                     for a, v in sorted(sa.items(), key=lambda x: -x[1])],
        "model": {"season": W_SEASON, "last10": W_LAST10, "rateLast10": RATE_LAST10, "toiRecent": TOI_RECENT,
                  "toiMinShare": TOI_MIN_SHARE, "fatigue": FATIGUE, "empirical": EMP_WEIGHT, "prevWeight": PREV_WEIGHT,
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
    """Tirs cadres de chaque joueur : [id, numero, poste, nom, tirs cadres, buts, passes, temps de jeu (s)]."""
    bx = fetch(f"/gamecenter/{gid}/boxscore")
    pbs = bx.get("playerByGameStats", {})

    def side(key):
        out = []
        for grp in ("forwards", "defense"):
            for x in pbs.get(key, {}).get(grp, []):
                sog = x.get("sog", x.get("shots"))
                out.append([x.get("playerId"), x.get("sweaterNumber"), x.get("position"), name_of(x.get("name")),
                            sog if sog is not None else 0, x.get("goals", 0), x.get("assists", 0), toi_sec(x.get("toi"))])
        out.sort(key=lambda r: (-(r[4] or 0), -(r[7] or 0)))
        return out

    per = bx.get("periodDescriptor") or {}
    clock = bx.get("clock") or {}
    return {"s": bx.get("gameState"), "hs": bx.get("homeTeam", {}).get("score"), "as": bx.get("awayTeam", {}).get("score"),
            "hg": bx.get("homeTeam", {}).get("sog"), "ag": bx.get("awayTeam", {}).get("sog"),
            "per": per.get("number"), "pt": per.get("periodType"), "clk": clock.get("timeRemaining"),
            "inter": clock.get("inIntermission"), "h": side("homeTeam"), "a": side("awayTeam")}


def update_live(now):
    today = us_today(now)
    first, last = today - timedelta(days=DAYS_BACK), today + timedelta(days=DAYS_AHEAD)
    days = {}
    d = first
    while d <= last:
        week = fetch(f"/schedule/{d.isoformat()}").get("gameWeek", [])
        for day in week:
            dd = day.get("date")
            if dd and first.isoformat() <= dd <= last.isoformat():
                days[dd] = [compact_game(g, dd) for g in day.get("games", [])]
        d += timedelta(days=7)
        time.sleep(PAUSE)

    old_box = {}
    if os.path.exists(LIVE_OUT):
        try:
            with open(LIVE_OUT, encoding="utf-8") as f:
                old_box = json.load(f).get("box", {})
        except (ValueError, OSError):
            old_box = {}

    box = {}
    for dd, games in days.items():
        for g in games:
            if g["state"] not in FINISHED:   # feuille de match seulement une fois le match fini
                continue
            key = str(g["id"])
            cached = old_box.get(key)
            if cached and cached.get("s") in FINISHED and g["state"] in FINISHED:
                box[key] = cached
                continue
            try:
                box[key] = boxscore(g["id"])
            except RuntimeError as e:
                print(e, file=sys.stderr)
                if cached:
                    box[key] = cached
            time.sleep(PAUSE)

    data = {
        "updated": now.isoformat(timespec="seconds"),
        "today": today.isoformat(),
        "days": [{"date": dd, "games": sorted(days[dd], key=lambda g: g["start"] or "")}
                 for dd in sorted(days)],
        "box": box,
    }
    changed = write_json(LIVE_OUT, data, keep_if_same_except="updated")
    n_games = sum(len(x["games"]) for x in data["days"])
    print(f"{len(data['days'])} jours, {n_games} matchs, {len(box)} feuilles de match -> "
          f"{LIVE_OUT}{'' if changed else ' (inchange)'}")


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
    ap.add_argument("--mode", choices=["full", "live"], default="full")
    args = ap.parse_args()
    now = datetime.now(timezone.utc)
    if args.mode == "full":
        update_players(now)
        write_seo(now)
    update_live(now)


if __name__ == "__main__":
    main()
