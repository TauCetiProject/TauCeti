/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination

/-!
# Sums of a linearly independent family in a finite set

For a family `v` linearly independent over a semiring of characteristic zero, only finitely many
lists of indices have a given sum of vectors (`LinearIndependent.finite_setOf_sum_map_eq`). Hence,
for a finite set `W` and a vector `x`, only finitely many lists `l = [i₁, …, iₙ]` have
`x + (v i₁ + ⋯ + v iₙ)` in `W`, and these sums leave `W` once `l` is long enough. The sum is over
the list, so an index that is repeated in `l` counts every time. The index type may be infinite, and
addition in the module only has to be cancellative.

## Main results

* `LinearIndependent.finite_setOf_add_sum_map_mem`: only finitely many lists have their translated
  sum in a given finite set.
* `LinearIndependent.exists_forall_add_sum_map_notMem`: the translated sums along all lists of at
  least a certain length lie outside a given finite set.
-/

public section

namespace LinearIndependent

variable {ι R M : Type*} [Semiring R] [CharZero R] [AddCommMonoid M]
  [IsCancelAdd M] [Module R M] {v : ι → M} {W : Set M}

/-- For a family `v` linearly independent over a semiring of characteristic zero, only finitely
many lists `l` of indices have `x + (l.map v).sum` in a given finite set. The sum is over the list,
with repetition. -/
theorem finite_setOf_add_sum_map_mem (hv : LinearIndependent R v) (hW : W.Finite) (x : M) :
    {l : List ι | x + (l.map v).sum ∈ W}.Finite :=
  (hW.preimage (add_right_injective x).injOn).preimage' fun y _ => hv.finite_setOf_sum_map_eq y

/-- For a family `v` linearly independent over a semiring of characteristic zero, the sums
`x + (l.map v).sum` leave a given finite set once the list `l` is long enough. The sum is over the
list, with repetition. -/
theorem exists_forall_add_sum_map_notMem (hv : LinearIndependent R v) (hW : W.Finite) (x : M) :
    ∃ n : ℕ, ∀ l : List ι, n ≤ l.length → x + (l.map v).sum ∉ W := by
  obtain ⟨b, hb⟩ := ((hv.finite_setOf_add_sum_map_mem hW x).image List.length).bddAbove
  exact ⟨b + 1, fun l hl hmem => absurd (hb ⟨l, hmem, rfl⟩) (by omega)⟩

end LinearIndependent
