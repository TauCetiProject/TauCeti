/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# The contested-garment rule

Two claimants with claims `a` and `b` split an estate `t`. Each first receives the amount
conceded by the other. They divide the remaining contested part equally. The share is
piecewise affine in the estate with breakpoints at the two claims.

## References

* A. Karlin and Y. Peres, *Game Theory, Alive*, Section 11.2.
-/

public section

namespace TauCeti.FairDivision

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {a b t : R}

/-- The award to the claimant of `a` against the claim `b` from an estate of size `t`. -/
def garmentShare (a b t : R) : R :=
  (t + max (t - b) 0 - max (t - a) 0) / 2

/-- The two shares exhaust the estate. -/
@[simp] theorem garmentShare_add_swap (a b t : R) :
    garmentShare a b t + garmentShare b a t = t := by
  unfold garmentShare
  ring

/-- The share is the midpoint of the concession by the other claimant and the first
claimant's demand capped at the estate. -/
theorem garmentShare_eq (a b t : R) :
    garmentShare a b t = (min t a + max (t - b) 0) / 2 := by
  unfold garmentShare
  rcases le_total t a with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Increasing the estate cannot decrease either claimant's share. -/
theorem monotone_garmentShare (a b : R) : Monotone (garmentShare a b) := by
  intro x y h
  rw [garmentShare_eq, garmentShare_eq]
  exact div_le_div_of_nonneg_right
    (add_le_add (min_le_min h le_rfl) (max_le_max (sub_le_sub_right h b) le_rfl)) zero_le_two

/-- A nonnegative claim receives a nonnegative share of a nonnegative estate. -/
theorem garmentShare_nonneg (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 ≤ garmentShare a b t := by
  rw [garmentShare_eq]
  exact div_nonneg (add_nonneg (le_min ht ha) (le_max_right _ _)) zero_le_two

/-- When the estate does not exceed the total claims, a claimant with a nonnegative claim
receives at most that claim. -/
theorem garmentShare_le (ha : 0 ≤ a) (ht : t ≤ a + b) : garmentShare a b t ≤ a := by
  rw [garmentShare_eq, div_le_iff₀ zero_lt_two, mul_two]
  exact add_le_add (min_le_right _ _) (max_le (sub_le_iff_le_add.mpr ht) ha)

omit [IsStrictOrderedRing R] in
/-- Equal claims split the estate equally. -/
@[simp] theorem garmentShare_self (a t : R) : garmentShare a a t = t / 2 := by
  unfold garmentShare
  rw [add_sub_cancel_right]

/-- Below both claims the entire estate is contested. -/
theorem garmentShare_of_le_of_le (ha : t ≤ a) (hb : t ≤ b) :
    garmentShare a b t = t / 2 := by
  rw [garmentShare_eq, min_eq_left ha, max_eq_right (sub_nonpos.mpr hb), add_zero]

/-- Between the two claims the smaller claimant receives half their claim. -/
theorem garmentShare_of_ge_of_le (ha : a ≤ t) (hb : t ≤ b) :
    garmentShare a b t = a / 2 := by
  rw [garmentShare_eq, min_eq_right ha, max_eq_right (sub_nonpos.mpr hb), add_zero]

/-- Between the two claims the larger claimant receives the estate less half the smaller
claim. -/
theorem garmentShare_of_le_of_ge (ha : t ≤ a) (hb : b ≤ t) :
    garmentShare a b t = t - b / 2 := by
  rw [garmentShare_eq, min_eq_left ha, max_eq_left (sub_nonneg.mpr hb)]
  ring

/-- Above both claims the two claimants bear equal losses. -/
theorem garmentShare_of_ge_of_ge (ha : a ≤ t) (hb : b ≤ t) :
    garmentShare a b t = a - (a + b - t) / 2 := by
  rw [garmentShare_eq, min_eq_right ha, max_eq_left (sub_nonneg.mpr hb)]
  ring

end TauCeti.FairDivision
