# Tirs cadrés NHL

Ce site récapitule les tirs cadrés de chaque joueur NHL, façon Flashscore :

- **Barre des jours** : les 3 derniers jours et les 7 suivants.
- **Matchs à venir** : pour chaque joueur, ses 10 derniers matchs, sa réussite de 1+ à 6+ tirs, sa probabilité, sa cote juste et le temps de jeu. Tu y trouves aussi les tirs concédés par l'adversaire et la fatigue.
- **Matchs terminés ou en cours** : le score et le nombre de tirs cadrés de chaque joueur. Les joueurs qui ont atteint la ligne choisie sont en vert. On voit aussi les buts, les passes et le temps de jeu.
- **Top du jour** : le joueur phare de chaque match et les plus réguliers. Une fois la journée finie, c'est le classement des meilleurs tireurs.
- **Fiche joueur** : le graphique de toute sa saison et les probabilités de 1+ à 6+.
- **Recherche** : n'importe quel joueur de la ligue, avec son prochain match.

Les mises à jour sont automatiques, à partir de l'API publique de la NHL :
- **Stats des joueurs** : 3 fois par jour, vers 10 h, 16 h et 22 h (heure de Paris).
- **Calendrier, scores et tirs cadrés des matchs terminés ou en cours** : toutes les 10 minutes, de 13 h à 10 h (heure de Paris). Les résultats d'un match apparaissent donc en général 10 à 20 minutes après la fin. GitHub peut parfois retarder ces lancements de quelques minutes.

## Mise en ligne (une seule fois, environ 10 minutes)

1. Crée un compte gratuit sur https://github.com, si tu n'en as pas.
2. Crée un nouveau dépôt : bouton **New repository**.
   - Nom : `nhl-tirs`.
   - Coche **Public** : GitHub Pages est gratuit pour les dépôts publics.
   - Clique sur **Create repository**.
3. Sur la page du dépôt, clique sur **uploading an existing file**.
   - Glisse tout le contenu du dossier dézippé : `docs`, `scripts`, `.github` et `README.md`.
   - Clique sur **Commit changes**.
   - Attention : le dossier `.github` est caché sur Mac et Windows. Affiche les fichiers cachés (Mac : Cmd + Maj + . dans le Finder), ou crée les deux fichiers à la main : **Add file › Create new file**, nom `.github/workflows/update-stats.yml`, puis colle le contenu ; même chose pour `.github/workflows/update-live.yml`.
4. Va dans **Settings › Pages**.
   - Dans « Build and deployment », choisis **Deploy from a branch**.
   - Branche `main`, dossier `/docs`.
   - Clique sur **Save**.
5. Va dans **Settings › Actions › General**.
   - Dans « Workflow permissions », coche **Read and write permissions**.
   - Clique sur **Save**.
6. Va dans l'onglet **Actions**.
   - Clique sur « Stats des joueurs », puis sur **Run workflow**. Cette première mise à jour prend environ 5 minutes et remplit aussi le calendrier et les résultats.
   - Les mises à jour automatiques démarrent ensuite toutes seules (« Stats des joueurs » et « Resultats en direct »).
7. Ton site est en ligne à l'adresse `https://TON-PSEUDO.github.io/nhl-tirs/`.

Ensuite, il n'y a plus rien à faire. Pour forcer une mise à jour, relance l'une des deux dans l'onglet **Actions**.

## Apparaître sur Google (optionnel)

Le site contient déjà ce qu'il faut pour être référencé : un titre, une description, un plan du site (`sitemap.xml`) et une image d'aperçu pour le partage du lien. Ces fichiers sont remplis automatiquement à la première mise à jour.

1. Va sur https://search.google.com/search-console et connecte-toi avec un compte Google.
2. Clique sur **Ajouter une propriété**, choisis **Préfixe de l'URL** et colle l'adresse de ton site (`https://TON-PSEUDO.github.io/nhl-tirs/`).
3. Pour prouver que le site est à toi, choisis la méthode **Balise HTML**. Copie la balise `<meta name="google-site-verification" ...>`, colle-la dans `docs/index.html` juste sous la ligne `<meta name="robots" ...>`, puis enregistre sur GitHub. Reviens dans la Search Console et clique sur **Valider**.
4. Dans **Sitemaps**, ajoute `sitemap.xml` et clique sur **Envoyer**.

Google mettra quelques jours à quelques semaines pour afficher le site dans ses résultats.

## Fichiers

- `scripts/update.py` récupère les données :
  - `--mode full` : stats des joueurs → `docs/players.json`, puis calendrier et résultats ;
  - `--mode live` : calendrier et résultats seulement → `docs/live.json`.
- `docs/index.html` est le site. Il calcule lui-même les probabilités à partir de `players.json`. `docs/og.png` est l'image d'aperçu quand tu partages le lien.
- `.github/workflows/update-stats.yml` et `update-live.yml` programment les deux mises à jour automatiques.

## Le modèle

1. **Projection** : rythme de tir de la saison (tirs cadrés par minute) × temps de jeu prévu (60 % des 5 derniers matchs + 40 % de la saison). Sans temps de jeu disponible : 65 % moyenne de la saison + 35 % des 10 derniers matchs.
2. **Adversaire** : la projection est multipliée par les tirs concédés par match de l'adversaire, divisés par la moyenne de la ligue.
3. **Fatigue** : −5 % si l'équipe a joué la veille.
4. **Probabilité** : loi binomiale négative, mélangée à 25 % avec la fréquence réelle de la saison.

Les réglages sont en haut de `scripts/update.py`.

## Limites

- Le site ne tient compte ni des blessures ni des compositions. Vérifie que le joueur joue.
