from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

#------------------------------------------Constraints---------------------------------------------------------------

def coherence_boat_constraint(solver, vpool, N, T):
    """Gère la contrainte : Si je pars, la barque doit être du bon côté."""
    for t in range(T):
        side = vpool.id(("side", t))
        for p in range(1, N + 1):
            # Aller implies Side=True (A)
            solver.add_clause([-vpool.id(("dep", t, p, "Aller")), side])
            # Retour implies Side=False (B)
            solver.add_clause([-vpool.id(("dep", t, p, "Ret")), -side])

def capacity_constraint(solver, vpool, N, T, c):
    """Gère la contrainte : Au plus C poules dans la barque."""
    for t in range(T):
        for sens in ["Aller", "Ret"]:
            # On récupère les littéraux de départ pour toutes les poules
            lits = [vpool.id(("dep", t, p, sens)) for p in range(1, N + 1)]
            
            # On génère les clauses "Au plus C"
            clauses = CardEnc.atmost(lits, bound=c, top_id=vpool.top)
            solver.append_formula(clauses)

def one_way_constraint(solver, vpool, N, T):
    """Contrainte : Une poule ne peut pas partir dans les 2 sens au même instant."""
    for t in range(T):
        for p in range(1, N + 1):
            lit_aller = vpool.id(("dep", t, p, "Aller"))
            lit_retour = vpool.id(("dep", t, p, "Ret"))
            
            # Clause : NON Aller OU NON Retour
            solver.add_clause([-lit_aller, -lit_retour])




def boat_departs(solver, vpool, N,time): #DEP_t
    # un depart a un temps time si il existe au moins une poule avec un depart en temps time
    d=[]
    for p in range(1,N+1):
        lit_aller = vpool.id(("dep", time, p, "Aller"))
        lit_retour = vpool.id(("dep", time, p, "Ret"))
        d.extend([lit_aller,lit_retour])
    solver.add_clause(d)









#-----------------------------------------------------------------------------------------------------------------------


def decode_model(model, vpool, N, T):
    """Transforme le modèle brut SAT en la liste de tuples demandée."""
    result = []
    # parcourt chaque instant t pour voir qui part
    for t in range(T + 1):
        chickens_on_boat = []
        
        # regarde pour chaque poule si elle part (Aller ou Retour)
        for p in range(1, N + 1):
            #  vérifie si la variable "dep" est VRAIE dans le modèle
            # check Aller
            id_aller = vpool.id(("dep", t, p, "Aller"))
            if id_aller in model:
                chickens_on_boat.append(p)
            
            #  check Retour (si besoin de l'afficher, sinon on l'ignore)
            id_ret = vpool.id(("dep", t, p, "Ret"))
            if id_ret in model:
                chickens_on_boat.append(p)
        
        # S'il y a des poules qui partent à cet instant, on l'ajoute au résultat
        if chickens_on_boat:
            result.append((t, sorted(chickens_on_boat)))
            
    return result









def gen_solution(durations: list[int], c: int, T: int) -> None | list[tuple]:
    # 1. DÉDUIRE LE NOMBRE DE POULES
    N = len(durations)
    
    # 2. Variable Pool
    vpool = IDPool()
    
    with Solver(name='g3') as s:
        
        # --- A. APPEL DE TES FONCTIONS DE CONTRAINTES ---
        coherence_boat_constraint(s, vpool, N, T)
        capacity_constraint(s, vpool, N, T, c)
        one_way_constraint(s, vpool, N, T)
        
    
        
        # --- B. ÉTAT INITIAL (t=0) ---
        # La barque est du côté A (True)
        s.add_clause([vpool.id(("side", 0))])
        
        # Toutes les poules sont en A (et pas en B)
        for p in range(1, N + 1):
            s.add_clause([vpool.id(("A", p, 0))])
            s.add_clause([-vpool.id(("B", p, 0))])

        # --- C. OBJECTIF FINAL (t=T) ---
        # On veut que TOUTES les poules soient en B à la fin
        for p in range(1, N + 1):
            s.add_clause([vpool.id(("B", p, T))])

        # --- D. RÉSOLUTION ---
        if s.solve():
            return decode_model(s.get_model(), vpool, N, T)
        else:
            return None

def find_duration(durations: list[int], c: int) -> int:
    pass



