from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool


# ==============================================================================
#                               CONSTRAINT FUNCTIONS
# ==============================================================================

def add_capacity_constraints(solver, vpool, N, max_solving_time, c):
    """
    Enforces that at most 'c' chickens can depart in a given direction at time t.
    Also enforces that a chicken cannot depart in both directions simultaneously.
    """
    for t in range(max_solving_time + 1): #for any time t between 0 and the time limit
        # Constraint: Max c chickens per traversal

        literals_aller = [vpool.id(("dep", t, p, "Aller")) for p in range(1, N + 1)] 
        literals_retour = [vpool.id(("dep", t, p, "Retour")) for p in range(1, N + 1)]

        solver.append_formula(CardEnc.atmost(literals_aller, bound=c, vpool=vpool)) # at most c chickens can embark
        solver.append_formula(CardEnc.atmost(literals_retour, bound=c, vpool=vpool))

        # Constraint: One direction at a time per chicken
        for p in range(1, N + 1):
            solver.add_clause([-vpool.id(("dep", t, p, "Aller")),
                               -vpool.id(("dep", t, p, "Retour"))])


def add_duration_selection_constraints(solver, vpool, N, T, durations, possible_durations):
    """
    Manages the selection of trip duration based on the chickens in the boat.
    """
    for t in range(T + 1):
        # Constraint: Max 1 active duration type per time step
        dur_lits = [vpool.id(("dur", t, d)) for d in possible_durations]
        solver.append_formula(CardEnc.atmost(dur_lits, bound=1, vpool=vpool))

        # Collect all departure literals for this time step
        all_deps = []
        for p in range(1, N + 1):
            depA = vpool.id(("dep", t, p, "Aller"))
            depB = vpool.id(("dep", t, p, "Retour"))
            all_deps.extend([depA, depB])

        # Constraint: If any departure happens, a duration MUST be selected
        for dep in all_deps:
            solver.add_clause([-dep] + dur_lits)

        # Constraint: If a duration IS selected, at least one chicken MUST depart
        for d in possible_durations:
            solver.add_clause([-vpool.id(("dur", t, d))] + all_deps)

        # Constraint: Duration Validity Rules
        for d in possible_durations:
            dur_td = vpool.id(("dur", t, d))

            # Rule 1: No chicken SLOWER than d can be in the boat
            for p_idx, speed in enumerate(durations):
                p = p_idx + 1
                if speed > d:
                    solver.add_clause([-dur_td, -vpool.id(("dep", t, p, "Aller"))])
                    solver.add_clause([-dur_td, -vpool.id(("dep", t, p, "Retour"))])

            # Rule 2: At least ONE chicken with EXACT speed d must be in the boat
            exact_speed_chickens = [i + 1 for i, s in enumerate(durations) if s == d]
            require_one = [-dur_td]
            for p in exact_speed_chickens:
                require_one.append(vpool.id(("dep", t, p, "Aller")))
                require_one.append(vpool.id(("dep", t, p, "Retour")))
            solver.add_clause(require_one)


def add_movement_and_busy_boat_constraints(solver, vpool, N, T, possible_durations):
    """
    Handles the arrival of chickens at t+d and locks the boat during transit.
    """
    for t in range(T + 1):
        for d in possible_durations:
            dur_td = vpool.id(("dur", t, d))

            # Check time bounds
            if t + d > T:
                solver.add_clause([-dur_td])  # Trip impossible if it exceeds T
                continue

            # Constraint: BUSY BOAT (Lock boat from t+1 to t+d-1)
            # If trip starts at t with duration d, no new trip can start until arrival.
            for k in range(1, d):
                if t + k <= T:
                    for d_other in possible_durations:
                        solver.add_clause([-dur_td, -vpool.id(("dur", t + k, d_other))])

            # Constraint: ARRIVALS (Chicken moves from source to dest at t+d)
            for p in range(1, N + 1):
                depA = vpool.id(("dep", t, p, "Aller"))
                depB = vpool.id(("dep", t, p, "Retour"))

                # Consistency: Must be at source to depart
                solver.add_clause([-depA, vpool.id(("A", p, t))])
                solver.add_clause([-depB, vpool.id(("B", p, t))])

                # Execution: Arrive at dest at t+d
                solver.add_clause([-depA, -dur_td, vpool.id(("B", p, t + d))])
                solver.add_clause([-depB, -dur_td, vpool.id(("A", p, t + d))])


def add_inertia_constraints(solver, vpool, N, T):
    """
    Ensures chickens stay where they are if they don't move,
    and disappear from the bank if they do depart.
    """
    for t in range(T):
        for p in range(1, N + 1):
            A_t = vpool.id(("A", p, t))
            B_t = vpool.id(("B", p, t))
            A_next = vpool.id(("A", p, t + 1))
            B_next = vpool.id(("B", p, t + 1))
            depA = vpool.id(("dep", t, p, "Aller"))
            depB = vpool.id(("dep", t, p, "Retour"))

            # Constraint: Exclusion (Can't be at A and B simultaneously)
            solver.add_clause([-A_t, -B_t])

            # Constraint: Departure Effect
            # If you depart, you are NOT at the bank at t+1 (you are in the boat)
            solver.add_clause([-depA, -A_next])
            solver.add_clause([-depB, -B_next])

            # Constraint: Inertia
            # If at A and NOT departing -> Stay at A
            solver.add_clause([-A_t, depA, A_next])
            solver.add_clause([-B_t, depB, B_next])

    # Final time step exclusion
    for p in range(1, N + 1):
        solver.add_clause([-vpool.id(("A", p, T)), -vpool.id(("B", p, T))])


def add_boat_dynamics_constraints(solver, vpool, N, T, possible_durations):
    """
    Manages the boat's location (side_t) and its movement.
    """
    for t in range(T + 1):
        side_t = vpool.id(("side", t))  # True=A, False=B

        # Constraint: To depart A, Boat must be at A
        for p in range(1, N + 1):
            solver.add_clause([-vpool.id(("dep", t, p, "Aller")), side_t])
            solver.add_clause([-vpool.id(("dep", t, p, "Retour")), -side_t])

        # Constraint: Boat Location Logic (Inertia & Arrival)
        if t > 0:
            side_prev = vpool.id(("side", t - 1))

            # Check for arrivals at time t
            arrival_lits = []
            for d in possible_durations:
                if t - d >= 0:
                    arrival_lits.append(vpool.id(("dur", t - d, d)))

            # If Arrival -> Side Flips
            for arr in arrival_lits:
                solver.add_clause([-arr, -side_prev, -side_t])
                solver.add_clause([-arr, side_prev, side_t])

            # If NO Arrival -> Side Stays
            # (-side_t OR side_prev OR arr1 OR arr2...)
            clause1 = [-side_t, side_prev] + arrival_lits
            clause2 = [side_t, -side_prev] + arrival_lits
            solver.add_clause(clause1)
            solver.add_clause(clause2)


def add_initial_and_goal_state(solver, vpool, N, T):
    """
    Sets the starting positions and the required end goal.
    """
    # Init: Boat at A, All Chickens at A
    solver.add_clause([vpool.id(("side", 0))])
    for p in range(1, N + 1):
        solver.add_clause([vpool.id(("A", p, 0))])
        solver.add_clause([-vpool.id(("B", p, 0))])

    # Goal: All Chickens at B at time T
    for p in range(1, N + 1):
        solver.add_clause([vpool.id(("B", p, T))])


# ==============================================================================
#                               MAIN SOLVER LOGIC
# ==============================================================================

def gen_solution(durations: list[int], c: int, T: int, print_result: bool = True):
    """
    Generates a schedule for chickens to cross a river within time T.
    Returns a list of tuples: (time, [list_of_chickens_departing]).
    """
    N = len(durations)
    vpool = IDPool()
    possible_durations = sorted(list(set(durations)))

    with Solver(name="glucose4") as s:

        # 1. Capacity & Physical Constraints
        add_capacity_constraints(s, vpool, N, T, c)

        # 2. Duration Logic
        add_duration_selection_constraints(s, vpool, N, T, durations, possible_durations)

        # 3. Movement & Evolution
        add_movement_and_busy_boat_constraints(s, vpool, N, T, possible_durations)

        # 4. Inertia & State Consistency
        add_inertia_constraints(s, vpool, N, T)

        # 5. Boat Side Dynamics
        add_boat_dynamics_constraints(s, vpool, N, T, possible_durations)

        # 6. Initial & Goal States
        add_initial_and_goal_state(s, vpool, N, T)
        solution = None
        res = []

        # Solve
        if s.solve():
            solution = decode_model(s.get_model(), vpool, N, T, durations)
            for time,travelling_chickens in solution:
                res.append((time,travelling_chickens))
            if print_result:
                print(res)
            return res
        else:
            return None


def decode_model(model, vpool, N, T, durations):
    """
    Decodes the model returned by the SAT solver into the specified format.
    """
    result = []
    mset = set(model)
    possible_durations = sorted(list(set(durations)))

    for t in range(T + 1):
        # Find active duration
        current_dur = 0
        for d in possible_durations:
            if vpool.id(("dur", t, d)) in mset:
                current_dur = d
                break

        if current_dur > 0:
            chickens = []
            direction = ""
            for p in range(1, N + 1):
                if vpool.id(("dep", t, p, "Aller")) in mset:
                    chickens.append(p)
                    direction = "Aller"
                elif vpool.id(("dep", t, p, "Retour")) in mset:
                    chickens.append(p)
                    direction = "Retour"

            # Simple list format as requested
            result.append((t, sorted(chickens)))

    return result


def find_duration(durations: list[int], c: int) -> int:
    """
    Performs a binary search in order to find the smallest time possible to solve the problem
    lower : Traversal duration of the most fearfull chicken
    upper : Worst T possible (at most 2 chickens do the traversal from A->B and the most fearfull chicken is among them)
    """
    lower = max(durations)
    upper = 2* (len(durations)-1)* lower
    sol = None
    while lower < upper:
        mid = (lower + upper) // 2
        if gen_solution(durations, c, mid, print_result=False) is not None:
            upper = mid  # Solution found -> check out if lower T has a solution
        else:
            lower = mid + 1  # minimal T is bigger
    print(lower)
    return lower

if __name__ == '__main__':
    gen_solution([1, 3, 6, 8], 2, 18)
    find_duration([1, 3, 6, 8], 2)

    