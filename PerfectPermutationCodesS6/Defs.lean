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
