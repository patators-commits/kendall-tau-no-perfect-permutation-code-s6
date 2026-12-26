module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section

namespace PerfectPermutationCodes

def WithinOne {n : ℕ} (c π : Equiv.Perm (Fin n)) : Prop :=
  π = c ∨ ∃ i j : Fin n, i.val + 1 = j.val ∧ π = c * Equiv.swap i j

def IsOnePerfect {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ π, ∃! c ∈ C, WithinOne c π

end PerfectPermutationCodes

namespace PerfectPermutationCodes

theorem no_perfect_code_six :
    ¬ ∃ C : Finset (Equiv.Perm (Fin 6)), IsOnePerfect C := by
  sorry

theorem no_perfect_code_twice_prime_three (p : ℕ) (_hp : p.Prime)
    (_hp3 : 3 ≤ p) (he : p = 3) :
    ¬ ∃ C : Finset (Equiv.Perm (Fin (2 * p))), IsOnePerfect C := by
  sorry

end PerfectPermutationCodes
