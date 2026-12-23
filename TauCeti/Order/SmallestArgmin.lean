/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

/-!
# The smallest minimizing index

A family `c : ι → α` of values in a linear order, indexed by a nonempty finite linear order,
attains its minimum, possibly at several indices. `TauCeti.smallestArgmin c` is the smallest index
at which it does: the minimizer with ties broken downwards.

## Main definitions

* `TauCeti.smallestArgmin c`: the smallest index minimizing `c`.

## Main results

* `TauCeti.apply_smallestArgmin_le`: `c` is minimal at `smallestArgmin c`.
* `TauCeti.smallestArgmin_le_iff`, `TauCeti.lt_smallestArgmin_iff`: comparison with a given index.
* `TauCeti.smallestArgmin_eq_iff`: `smallestArgmin c = j` exactly when `c j` is at most every value
  of `c` and strictly below all values at indices smaller than `j`.
* `TauCeti.smallestArgmin_congr`: two families which compare their values in the same way have the
  same smallest minimizer.
-/

public section

namespace TauCeti

variable {ι α β : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder α] [LinearOrder β]

/-- The smallest index minimizing `c`. -/
def smallestArgmin (c : ι → α) : ι :=
  (Finset.univ.filter fun j ↦ ∀ i, c j ≤ c i).min' <| by
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i ↦ hj i (Finset.mem_univ _)⟩⟩

/-- A family is minimal at its smallest minimizing index. -/
theorem apply_smallestArgmin_le (c : ι → α) (i : ι) : c (smallestArgmin c) ≤ c i :=
  (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun j ↦ ∀ i, c j ≤ c i) _)).2 i

/-- The smallest minimizing index is at most every minimizing index. -/
theorem smallestArgmin_le {c : ι → α} {j : ι} (hj : ∀ i, c j ≤ c i) : smallestArgmin c ≤ j :=
  Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)

/-- The smallest minimizing index is at most `k` exactly when some index up to `k` minimizes. -/
theorem smallestArgmin_le_iff {c : ι → α} {k : ι} :
    smallestArgmin c ≤ k ↔ ∃ j ≤ k, ∀ i, c j ≤ c i :=
  ⟨fun h ↦ ⟨_, h, apply_smallestArgmin_le c⟩, fun ⟨_, hjk, hj⟩ ↦ (smallestArgmin_le hj).trans hjk⟩

/-- The smallest minimizing index exceeds `k` exactly when every value at an index up to `k` is
strictly above some value of the family. -/
theorem lt_smallestArgmin_iff {c : ι → α} {k : ι} :
    k < smallestArgmin c ↔ ∀ j ≤ k, ∃ i, c i < c j := by
  simp only [← not_le, smallestArgmin_le_iff, not_exists, not_and, not_forall]

/-- The smallest minimizing index is `j` exactly when `c j` is at most every value and strictly
below the values at smaller indices. -/
theorem smallestArgmin_eq_iff {c : ι → α} {j : ι} :
    smallestArgmin c = j ↔ (∀ i, c j ≤ c i) ∧ ∀ i < j, c j < c i := by
  constructor
  · rintro rfl
    refine ⟨apply_smallestArgmin_le c, fun i hi ↦ lt_of_not_ge fun h ↦ hi.not_ge ?_⟩
    exact smallestArgmin_le fun k ↦ h.trans (apply_smallestArgmin_le c k)
  · rintro ⟨hle, hlt⟩
    refine (smallestArgmin_le hle).antisymm (le_of_not_gt fun h ↦ ?_)
    exact (hlt _ h).not_ge (apply_smallestArgmin_le c j)

/-- The smallest minimizing index depends only on how the values compare with each other. -/
theorem smallestArgmin_congr {c : ι → α} {d : ι → β} (h : ∀ i j, c i ≤ c j ↔ d i ≤ d j) :
    smallestArgmin c = smallestArgmin d := by
  refine smallestArgmin_eq_iff.2 ⟨fun i ↦ (h _ _).2 (apply_smallestArgmin_le d i), fun i hi ↦ ?_⟩
  rw [← not_le, h, not_le]
  exact (smallestArgmin_eq_iff.1 rfl).2 i hi

/-- The smallest minimizing index of a constant family is the least index. -/
@[simp]
theorem smallestArgmin_const [OrderBot ι] (a : α) : smallestArgmin (fun _ : ι ↦ a) = ⊥ :=
  smallestArgmin_eq_iff.2 ⟨fun _ ↦ le_rfl, fun _ hi ↦ absurd hi not_lt_bot⟩

end TauCeti
