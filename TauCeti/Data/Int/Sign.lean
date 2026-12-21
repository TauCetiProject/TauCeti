/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.Linarith

/-!
# Sign factors of integers

The factor `if x < 0 then -1 else 1` is the sign of a nonzero integer `x`, occurring for instance in
the Kronecker symbol at the denominator `-1`. For `|a| < M`, the signs of `a - m * M` and of `m`
cancel except at `m = 0`.

## Main statements

* `Int.ite_lt_zero_eq_sign`: for `x ≠ 0`, `(if x < 0 then -1 else 1) = x.sign`.
* `Int.sign_eq_units_iff`: for a unit `u` and `x ≠ 0`, `x.sign = u` exactly when `0 ≤ u * x`.
* `Int.sign_sub_mul_add_sign`: for `|a| < M`, the signs of `a - m * M` and `m` cancel, except
  at `m = 0`, where their sum is `a.sign`.
-/

public section

namespace Int

/-- The sign of a nonzero integer squares to one. -/
theorem sign_mul_sign_of_ne_zero {x : ℤ} (hx : x ≠ 0) : x.sign * x.sign = 1 := by
  rw [← abs_mul_abs_self, abs_sign_of_ne_zero hx, one_mul]

/-- For `x ≠ 0`, the sign factor `if x < 0 then -1 else 1` is the sign of `x`. -/
theorem ite_lt_zero_eq_sign {x : ℤ} (hx : x ≠ 0) :
    (if x < 0 then -1 else 1 : ℤ) = x.sign := by
  rcases hx.lt_or_gt with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, ite_eq_left h]
  · rw [Int.sign_eq_one_of_pos h, ite_eq_right h.not_gt]

/-- For a unit `u` of `ℤ` and a nonzero integer `x`, `x.sign = u` exactly when `0 ≤ u * x`. -/
theorem sign_eq_units_iff {u : ℤˣ} {x : ℤ} (hx : x ≠ 0) :
    x.sign = (u : ℤ) ↔ 0 ≤ (u : ℤ) * x := by
  rcases units_eq_one_or u with rfl | rfl <;> rcases hx.lt_or_gt with h | h <;>
    simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, h.le, h.not_ge]

/-- For `|a| < M`, the signs of `a - m * M` and of `m` cancel, except at `m = 0`, where their
sum is `a.sign`. -/
theorem sign_sub_mul_add_sign {a M : ℤ} (h : |a| < M) (m : ℤ) :
    (a - m * M).sign + m.sign = if m = 0 then a.sign else 0 := by
  rw [abs_lt] at h
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [Int.sign_eq_one_of_pos (by nlinarith), Int.sign_eq_neg_one_of_neg hm]
    simp [hm.ne]
  · simp
  · rw [Int.sign_eq_neg_one_of_neg (by nlinarith), Int.sign_eq_one_of_pos hm]
    simp [hm.ne']

/-- Integers with the same sign have the same absolute difference as their magnitudes. -/
theorem abs_sub_eq_abs_abs_sub_abs_of_sign_eq {x y : ℤ} (h : x.sign = y.sign) :
    |x - y| = |(|x| - |y|)| := by
  rcases le_total 0 x with hx | hx
  · have hy : 0 ≤ y := Int.sign_nonneg_iff.mp (h ▸ Int.sign_nonneg_iff.mpr hx)
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
  · have hy : y ≤ 0 := Int.sign_nonpos_iff.mp (h ▸ Int.sign_nonpos_iff.mpr hx)
    rw [abs_of_nonpos hx, abs_of_nonpos hy, neg_sub_neg, abs_sub_comm]

end Int

end
