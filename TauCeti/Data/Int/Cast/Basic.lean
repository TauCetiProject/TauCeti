/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Cast.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
# Natural and integer casts

Basic identities for casts of natural numbers and integers into an additive group with one:
* `Nat.cast_sub_sub_cast_sub`: the difference of two opposite truncated natural differences is the
  difference of the original natural casts.
* `Int.cast_add_one`: the cast of the successor of an integer is the successor of its cast, the
  integer counterpart of Mathlib's `Nat.cast_add_one`.
* `Int.natCast_natAbs_eq_of_mul_nonneg`: integers with nonnegative product and equal casts also
  have equal casts of their absolute values.
* `Int.toNat_natCast_mul`: multiplying an integer by a natural number multiplies its positive part
  by that number.
-/

public section

namespace Nat

/-- Opposite truncated differences recover the difference after casting to an additive group
with one. -/
@[simp]
theorem cast_sub_sub_cast_sub {R : Type*} [AddGroupWithOne R] (a b : ℕ) :
    ((a - b : ℕ) : R) - ((b - a : ℕ) : R) = (a : R) - b := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h, zero_sub, neg_sub]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_zero, Nat.cast_sub h]

end Nat

namespace Int

/-- A nonnegative integer difference casts through its natural part. -/
theorem cast_toNat_sub_of_le {R : Type*} [AddGroupWithOne R] {a b : ℤ} (h : a ≤ b) :
    ((b - a).toNat : R) = (b : R) - a := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h), Int.cast_sub]

/-- The cast of the successor of an integer is the successor of its cast. -/
theorem cast_add_one {R : Type*} [AddGroupWithOne R] (m : ℤ) : ((m + 1 : ℤ) : R) = m + 1 := by
  rw [Int.cast_add, Int.cast_one]

/-- If two integers have nonnegative product and equal casts in an additive group with one, then
their absolute values also have equal casts. -/
theorem natCast_natAbs_eq_of_mul_nonneg {R : Type*} [AddGroupWithOne R] {z w : ℤ}
    (hzw : 0 ≤ z * w) (h : (z : R) = w) : (z.natAbs : R) = w.natAbs := by
  rw [← Int.cast_natCast (R := R), ← Int.cast_natCast (R := R)]
  rcases mul_nonneg_iff.mp hzw with ⟨hz, hw⟩ | ⟨hz, hw⟩
  · rw [Int.natAbs_of_nonneg hz, Int.natAbs_of_nonneg hw, h]
  · rw [Int.ofNat_natAbs_of_nonpos hz, Int.ofNat_natAbs_of_nonpos hw, Int.cast_neg, Int.cast_neg, h]

/-- Multiplying an integer by a natural number `c` multiplies its positive part by `c`. -/
@[simp]
theorem toNat_natCast_mul (c : ℕ) (a : ℤ) : ((c : ℤ) * a).toNat = c * a.toNat := by
  rcases le_total 0 a with h | h
  · rw [Int.toNat_mul (Int.natCast_nonneg c) h, Int.toNat_natCast]
  · rw [Int.toNat_eq_zero.2 h, Int.toNat_eq_zero.2 (Int.mul_nonpos_of_nonneg_of_nonpos
      (Int.natCast_nonneg c) h), mul_zero]

end Int
