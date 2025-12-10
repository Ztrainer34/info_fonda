from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def evolution_constraint(solver, vpool, durations, N, T):
    """Gère le mouvement : si une poule part à t, elle arrive de l'autre côté à t+d."""
    for t in range(T + 1):
        for d in durations:
            if t + d > T:
                continue
            for p in range(1, N + 1):
                # ALLER : (A_t ET dep_Aller ET dur_d) -> B_{t+d}
                solver.add_clause([
                    -vpool.id(("A", p, t)),
                    -vpool.id(("dep", t, p, "Aller")),
                    -vpool.id(("dur", t, d)),
                    vpool.id(("B", p, t + d))
                ])
                # RETOUR : (B_t ET dep_Ret ET dur_d) -> A_{t+d}
                solver.add_clause([
                    -vpool.id(("B", p, t)),
                    -vpool.id(("dep", t, p, "Retour")), # Corrigé 'Ret' -> 'Retour' pour cohérence
                    -vpool.id(("dur", t, d)),
                    vpool.id(("A", p, t + d))
                ])

def coherence_boat_constraint(solver, vpool, N, T):
    """La barque doit être du bon côté pour partir."""
    for t in range(T):
        side = vpool.id(("side", t))
        for p in range(1, N + 1):
            solver.add_clause([-vpool.id(("dep", t, p, "Aller")), side])
            solver.add_clause([-vpool.id(("dep", t, p, "Retour")), -side])

def capacity_constraint(solver, vpool, N, T, c):
    """Au plus C poules dans la barque."""
    for t in range(T + 1):
        for sens in ["Aller", "Retour"]:
            lits = [vpool.id(("dep", t, p, sens)) for p in range(1, N + 1)]
            clauses = CardEnc.atmost(lits, bound=c, vpool=vpool)
            solver.append_formula(clauses)

def one_way_constraint(solver, vpool, N, T):
    """Une poule ne peut pas partir dans les 2 sens en même temps."""
    for t in range(T + 1):
        for p in range(1, N + 1):
            solver.add_clause([-vpool.id(("dep", t, p, "Aller")), -vpool.id(("dep", t, p, "Retour"))])

def decode_model(model, vpool, N, T):
    """Traduit le modèle SAT en liste de tuples (t, poules)."""
    result = []
    for t in range(T + 1):
        chickens_on_boat = []
        for p in range(1, N + 1):
            if vpool.id(("dep", t, p, "Aller")) in model:
                chickens_on_boat.append(p)
            elif vpool.id(("dep", t, p, "Retour")) in model:
                chickens_on_boat.append(p)
        if chickens_on_boat:
            result.append((t, sorted(chickens_on_boat)))
    return result

def gen_solution(durations: list[int], c: int, T: int) -> None | list[tuple]:
    """Orchestre la résolution du problème pour un temps T donné."""
    N = len(durations)
    vpool = IDPool()

    with Solver(name='minicard') as s:
        # 1. Appel des contraintes fournies
        coherence_boat_constraint(s, vpool, N, T)
        capacity_constraint(s, vpool, N, T, c)
        one_way_constraint(s, vpool, N, T)
        evolution_constraint(s, vpool, durations, N, T) # Ajout de votre fonction

        # 2. État initial (cite: 56)
        s.add_clause([vpool.id(("side", 0))])
        for p in range(1, N + 1):
            s.add_clause([vpool.id(("A", p, 0))])
            s.add_clause([-vpool.id(("B", p, 0))])

        # 3. Objectif final (cite: 64)
        for p in range(1, N + 1):
            s.add_clause([vpool.id(("B", p, T))])

        # 4. Résolution (cite: 32)
        if s.solve():
            return decode_model(s.get_model(), vpool, N, T)
        return None

def find_duration(durations: list[int], c: int) -> int:
    """Recherche le temps T minimal par incrémentation."""
    T = 0
    while True:
        if gen_solution(durations, c, T) is not None:
            return T
        T += 1 # Incrémentation simple pour trouver le minimum (cite: 23)


print(gen_solution ([1, 3, 6, 8], 2, 18))