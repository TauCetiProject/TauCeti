/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Int

/-!
# Sums over integer segments in characteristic two

In a `ZMod 2`-module every element is its own negative, so sums over an integer segment can be
taken without orientation: the segment between two integers `a` and `b` is
`Finset.Ico (min a b) (max a b)`, whichever of `a` and `b` is larger. This file proves the two
facts about such unoriented sums that a cubical homotopy along an integer coordinate needs.

Moving one end of the segment by one changes the sum by the term at that end:
`∑_{[a, b)} g + ∑_{[a, b + 1)} g = g b`, where `[a, b)` denotes the unoriented segment
(`Finset.sum_Ico_min_max_add_sum_Ico_min_max_add_one_right`, and
`Finset.sum_Ico_min_max_add_sum_Ico_min_max_add_one_left` at the other end). And the sums
`g j + g (j + 1)` telescope: `∑_{[a, b)} (g j + g (j + 1)) = g a + g b`
(`Finset.sum_Ico_min_max_add_add_one`, from its oriented form `Finset.sum_Ico_add_add_one_of_le`).

## Main results

* `Finset.sum_Ico_min_max_add_sum_Ico_min_max_add_one_right` and
  `Finset.sum_Ico_min_max_add_sum_Ico_min_max_add_one_left`: moving an end of an unoriented
  segment by one adds the term at that end.
* `Finset.sum_Ico_add_add_one_of_le` and `Finset.sum_Ico_min_max_add_add_one`: telescoping over
  an oriented and an unoriented segment.
-/

public section

namespace Finset

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

/-- Moving the right end `b` of the unoriented segment between `a` and `b` by one changes the sum
over it by the term at `b`, in characteristic two. -/
theorem sum_Ico_min_max_add_sum_Ico_min_max_add_one_right (g : ℤ → M) (a b : ℤ) :
    ∑ j ∈ Ico (min a b) (max a b), g j + ∑ j ∈ Ico (min a (b + 1)) (max a (b + 1)), g j =
      g b := by
  rcases le_or_gt a b with h | h
  · rw [min_eq_left h, max_eq_right h, min_eq_left (by omega), max_eq_right (by omega),
      ← insert_Ico_right_eq_Ico_add_one h, sum_insert right_notMem_Ico, add_left_comm,
      ZModModule.add_self, add_zero]
  · rw [min_eq_right h.le, max_eq_left h.le, min_eq_right (by omega : b + 1 ≤ a),
      max_eq_left (by omega : b + 1 ≤ a), ← insert_Ico_add_one_left_eq_Ico h,
      sum_insert (by simp), add_assoc, ZModModule.add_self, add_zero]

/-- Moving the left end `a` of the unoriented segment between `a` and `b` by one changes the sum
over it by the term at `a`, in characteristic two. -/
theorem sum_Ico_min_max_add_sum_Ico_min_max_add_one_left (g : ℤ → M) (a b : ℤ) :
    ∑ j ∈ Ico (min a b) (max a b), g j + ∑ j ∈ Ico (min (a + 1) b) (max (a + 1) b), g j =
      g a := by
  rw [min_comm a, max_comm a, min_comm (a + 1), max_comm (a + 1)]
  exact sum_Ico_min_max_add_sum_Ico_min_max_add_one_right g b a

/-- **Telescoping in characteristic two.** For `a ≤ b`, the sums `g j + g (j + 1)` over
`a ≤ j < b` add up to `g a + g b`. -/
theorem sum_Ico_add_add_one_of_le (g : ℤ → M) {a b : ℤ} (h : a ≤ b) :
    ∑ j ∈ Ico a b, (g j + g (j + 1)) = g a + g b := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  induction n with
  | zero => simp [ZModModule.add_self]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← insert_Ico_right_eq_Ico_add_one (by omega),
      sum_insert right_notMem_Ico, ih (by omega), add_comm, ZModModule.add_add_add_cancel]

/-- **Telescoping over an unoriented segment in characteristic two.** The sums `g j + g (j + 1)`
over the integers `j` from `a` to `b`, either way round, add up to `g a + g b`. -/
theorem sum_Ico_min_max_add_add_one (g : ℤ → M) (a b : ℤ) :
    ∑ j ∈ Ico (min a b) (max a b), (g j + g (j + 1)) = g a + g b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, sum_Ico_add_add_one_of_le g h]
  · rw [min_eq_right h, max_eq_left h, sum_Ico_add_add_one_of_le g h, add_comm]

end Finset
