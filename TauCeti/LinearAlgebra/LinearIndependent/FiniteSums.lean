/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination

/-!
# Sums of a linearly independent family in a finite set

For a family `v` linearly independent over a ring of characteristic zero, only finitely many lists
of indices have a given sum of vectors (`LinearIndependent.finite_setOf_sum_map_eq`). Hence, for a
finite set `W` and a vector `x`, only finitely many lists `l` have `x + ∑ i ∈ l, v i` in `W`, and
the sums along all long enough lists leave `W`. The index type may be infinite.

## Main results

* `LinearIndependent.finite_setOf_add_sum_map_mem`: only finitely many lists have their translated
  sum in a given finite set.
* `LinearIndependent.exists_forall_add_sum_map_notMem`: the translated sums along all lists of at
  least a certain length lie outside a given finite set.
-/

public section

namespace LinearIndependent

variable {ι R M : Type*} [Ring R] [CharZero R] [AddCommGroup M] [Module R M] {v : ι → M}
  {W : Set M}

/-- For a family `v` linearly independent over a ring of characteristic zero, only finitely many
lists `l` of indices have `x + ∑ i ∈ l, v i` in a given finite set. -/
theorem finite_setOf_add_sum_map_mem (hv : LinearIndependent R v) (hW : W.Finite) (x : M) :
    {l : List ι | x + (l.map v).sum ∈ W}.Finite :=
  hW.preimage' fun y _ => (hv.finite_setOf_sum_map_eq (y - x)).subset fun _ hl =>
    eq_sub_of_add_eq' hl

/-- For a family `v` linearly independent over a ring of characteristic zero, the sums
`x + ∑ i ∈ l, v i` leave a given finite set once the list `l` is long enough. -/
theorem exists_forall_add_sum_map_notMem (hv : LinearIndependent R v) (hW : W.Finite) (x : M) :
    ∃ n : ℕ, ∀ l : List ι, n ≤ l.length → x + (l.map v).sum ∉ W := by
  obtain ⟨b, hb⟩ := ((hv.finite_setOf_add_sum_map_mem hW x).image List.length).bddAbove
  exact ⟨b + 1, fun l hl hmem => absurd (hb ⟨l, hmem, rfl⟩) (by omega)⟩

end LinearIndependent
