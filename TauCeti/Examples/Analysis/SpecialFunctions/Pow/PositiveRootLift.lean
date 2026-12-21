/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.PositiveRootLift.Basic

/-!
# Checks for the positive root lift

The positive root lift `TauCeti.positiveRootLift d x` takes the nonnegative `d`-th root of each
coordinate of a nonnegative real tuple `x`. The checks compute it in small cases, for one-point
tuples, and show what positivity and the condition `d ≠ 0` exclude.

* For `x = 1 / 4` and `d = 2` the lift is `1 / 2`, whose square is `1 / 4`. The other square root
  `-1 / 2` of `1 / 4` is negative, so it is not the lift.
* For `x = 1 / 16` and `d = 4` the lift is `1 / 2`, and its square `1 / 4` is the lift for `d = 2`,
  as compatibility under multiplying the denominator requires. The negative fourth root `-1 / 2`
  of `1 / 16` has no real square root, so no eighth root of `1 / 16` squares to it.
* For `d = 1` the lift is the tuple itself, here `1 / 2`. For `d = 0` it is the junk value `1`,
  whose `0`-th power is `1 ≠ 1 / 2`: the condition `d ≠ 0` cannot be dropped.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, arXiv:1712.04887v3, after (42), p. 36.
-/

public section

namespace TauCeti.Examples

/-- *test_root_lift_quarter*: for `d = 2` the lift of `1 / 4` is `1 / 2`. -/
theorem positiveRootLift_two_quarter : positiveRootLift 2 (fun _ : Unit ↦ (1 / 4 : ℝ)) () = 1 / 2 :=
  ((eq_positiveRootLift_iff two_ne_zero (by norm_num) (by norm_num)).2 (by norm_num)).symm

/-- *test_root_lift_quarter_neg*: `-1 / 2` is a square root of `1 / 4` but not its lift. -/
example :
    (-1 / 2 : ℝ) ^ 2 = 1 / 4 ∧ -1 / 2 ≠ positiveRootLift 2 (fun _ : Unit ↦ (1 / 4 : ℝ)) () := by
  rw [positiveRootLift_two_quarter]
  norm_num

/-- *test_root_lift_sixteenth*: for `d = 4` the lift of `1 / 16` is `1 / 2`. -/
theorem positiveRootLift_four_sixteenth :
    positiveRootLift 4 (fun _ : Unit ↦ (1 / 16 : ℝ)) () = 1 / 2 :=
  ((eq_positiveRootLift_iff four_ne_zero (by norm_num) (by norm_num)).2 (by norm_num)).symm

/-- *test_root_lift_compatible*: by compatibility under multiplying the denominator, the lift of
`1 / 16` for `d = 2` is the square `1 / 4` of its lift `1 / 2` for `d = 4`. -/
example : positiveRootLift 2 (fun _ : Unit ↦ (1 / 16 : ℝ)) () = 1 / 4 := by
  have h := positiveRootLift_mul_pow (e := 2) (d := 2) (x := fun _ : Unit ↦ (1 / 16 : ℝ)) (i := ())
    two_ne_zero (by norm_num)
  rw [show 2 * 2 = 4 by norm_num, positiveRootLift_four_sixteenth] at h
  rw [← h]
  norm_num

/-- *test_root_lift_sixteenth_neg*: the negative fourth root `-1 / 2` of `1 / 16` is the square of
no real number, so no eighth root of `1 / 16` squares to it. -/
example : (-1 / 2 : ℝ) ^ 4 = 1 / 16 ∧ ∀ y : ℝ, y ^ 2 ≠ -1 / 2 :=
  ⟨by norm_num, fun y hy ↦ by nlinarith [sq_nonneg y]⟩

/-- *test_root_lift_one*: for `d = 1` the lift of `1 / 2` is `1 / 2`. -/
example : positiveRootLift 1 (fun _ : Unit ↦ (1 / 2 : ℝ)) () = 1 / 2 := by
  simp

/-- *test_root_lift_zero*: for `d = 0` the lift of `1 / 2` is `1`, whose `0`-th power is not
`1 / 2`. -/
example : positiveRootLift 0 (fun _ : Unit ↦ (1 / 2 : ℝ)) () = 1 ∧
    positiveRootLift 0 (fun _ : Unit ↦ (1 / 2 : ℝ)) () ^ 0 ≠ 1 / 2 :=
  ⟨by simp, by norm_num⟩

end TauCeti.Examples
