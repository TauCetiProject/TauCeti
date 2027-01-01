/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Positive and negative parts of integers

The positive part of an integer `a` is `a.toNat` and its negative part is `(-a).toNat`. The
integer `a` lies between `0` and `b`, in the sense that `0 ≤ a * b` and `|a| ≤ |b|`, exactly when
both parts of `a` are at most the corresponding parts of `b`. This is the coordinatewise form of
the conformal order on integer vectors used for Graver bases.

Since `a` is the difference of its two parts, a relation between elements of a monoid that involves
the power `u ^ a` of a unit `u` is equivalent to one with natural powers of `u` on both sides.

## Main statements

* `Int.mul_nonneg_and_abs_le_abs_iff_toNat_le`: `0 ≤ a * b ∧ |a| ≤ |b|` exactly when
  `a.toNat ≤ b.toNat` and `(-a).toNat ≤ (-b).toNat`.
* `Units.eq_zpow_mul_iff_pow_toNat_mul_eq`: `x = u ^ a * y` exactly when
  `u ^ (-a).toNat * x = u ^ a.toNat * y`.
-/

public section

namespace Int

/-- Two integers `a`, `b` satisfy `0 ≤ a * b` and `|a| ≤ |b|` exactly when the positive and
negative parts of `a` are at most those of `b`. -/
theorem mul_nonneg_and_abs_le_abs_iff_toNat_le (a b : ℤ) :
    0 ≤ a * b ∧ |a| ≤ |b| ↔ a.toNat ≤ b.toNat ∧ (-a).toNat ≤ (-b).toNat := by
  rw [mul_nonneg_iff]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [abs_of_nonneg, abs_of_nonpos, ha, hb, true_and, and_true, true_or, or_true] <;>
    omega

end Int

/-- For a unit `u` of a monoid and an integer `a`, `x = u ^ a * y` exactly when
`u ^ (-a).toNat * x = u ^ a.toNat * y`. The second relation has natural powers of `u` only. -/
theorem Units.eq_zpow_mul_iff_pow_toNat_mul_eq {M : Type*} [Monoid M] (u : Mˣ) (a : ℤ) {x y : M} :
    x = ((u ^ a : Mˣ) : M) * y ↔ (u : M) ^ (-a).toNat * x = (u : M) ^ a.toNat * y := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg a, ← neg_add_eq_sub, zpow_add, zpow_neg]
  rw [zpow_natCast, zpow_natCast, val_mul, mul_assoc, eq_inv_mul_iff_mul_eq, val_pow_eq_pow_val,
    val_pow_eq_pow_val]
