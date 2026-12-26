/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Int.WithZero

/-!
# Rational and real realizations of `ℤᵐ⁰`

This file constructs the monoid-with-zero homomorphism from `ℤᵐ⁰` to the nonnegative rationals
that sends an integer exponent `n` to `e ^ n`. It is the rational-valued counterpart of
Mathlib's `WithZeroMulInt.toNNReal` and is useful when a discretely valued field has an
integer-valued normalization whose associated absolute value is rational.

It also constructs `WithZeroMulInt.toReal`, which is `WithZeroMulInt.toNNReal` followed by the
inclusion of `ℝ≥0` in `ℝ`, for use where a real-valued absolute value is wanted.

## Main definitions

* `WithZeroMulInt.toNNRat`: sends `0` to `0` and a nonzero exponent `n` to `e ^ n`.
* `WithZeroMulInt.toReal`: the same map with a base in `ℝ≥0` and values in `ℝ`.

## Main results

* `WithZeroMulInt.toNNRat_strictMono`: the map is strictly increasing when `1 < e`.
* `WithZeroMulInt.toNNReal_monotone`: Mathlib's `WithZeroMulInt.toNNReal` is monotone when
  `1 ≤ e`, which Mathlib only records as strict monotonicity for `1 < e`.
* `WithZeroMulInt.toReal_monotone` and `WithZeroMulInt.toReal_strictMono`: the corresponding
  statements for `WithZeroMulInt.toReal`.

The statements about `toNNRat` follow Mathlib's `WithZeroMulInt.toNNReal`, with codomain `ℚ≥0`
instead of `ℝ≥0`; the map itself is built from Mathlib's `WithZero.lift'` and `zpowersHom`.
-/

public section
noncomputable section

open Multiplicative WithZero
open scoped NNRat NNReal

namespace WithZeroMulInt

/-- The monoid-with-zero homomorphism `ℤᵐ⁰ → ℚ≥0` sending a nonzero exponent `n` to `e ^ n`.

This is the nonnegative-rational counterpart of Mathlib's `WithZeroMulInt.toNNReal`. -/
def toNNRat {e : ℚ≥0} (he : e ≠ 0) : ℤᵐ⁰ →*₀ ℚ≥0 where
  __ := WithZero.lift' <|
    (Units.coeHom ℚ≥0).comp <| zpowersHom ℚ≥0ˣ (Units.mk0 e he)

/-- On a finite exponent, `toNNRat` is the corresponding integer power of its base. -/
@[simp]
theorem toNNRat_coe {e : ℚ≥0} (he : e ≠ 0) (n : Multiplicative ℤ) :
    toNNRat he (n : ℤᵐ⁰) = e ^ n.toAdd := by
  simp [toNNRat]

/-- The value of `toNNRat` at a nonzero element `x` is `e ^ WithZero.log x`. -/
theorem toNNRat_apply_of_ne_zero {e : ℚ≥0} (he : e ≠ 0) {x : ℤᵐ⁰} (hx : x ≠ 0) :
    toNNRat he x = e ^ log x := by
  rw [← toAdd_unzero_eq_log hx, ← toNNRat_coe, coe_unzero]

/-- The map `toNNRat` is strictly increasing when its base is greater than one. -/
theorem toNNRat_strictMono {e : ℚ≥0} (he : 1 < e) :
    StrictMono (toNNRat he.ne_zero) := by
  simp [StrictMono, WithZero.forall, zpow_pos he.pos, he]

/-- For a base different from zero and one, `toNNRat` takes the value one only at exponent
one, which represents the integer exponent zero in `ℤᵐ⁰`. -/
theorem toNNRat_eq_one_iff {e : ℚ≥0} (x : ℤᵐ⁰) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    toNNRat he0 x = 1 ↔ x = 1 := by
  cases x <;> simp [zpow_eq_one_iff_right₀ bot_le he1, ← coe_one]

/-- For a base greater than one, strict comparison with one in `ℚ≥0` is strict comparison with
one in `ℤᵐ⁰`. -/
theorem toNNRat_lt_one_iff {e : ℚ≥0} {x : ℤᵐ⁰} (he : 1 < e) :
    toNNRat he.ne_zero x < 1 ↔ x < 1 := by
  rw [← (toNNRat_strictMono he).lt_iff_lt, map_one]

/-- For a base greater than one, comparison with one in `ℚ≥0` is comparison with one in
`ℤᵐ⁰`. -/
theorem toNNRat_le_one_iff {e : ℚ≥0} {x : ℤᵐ⁰} (he : 1 < e) :
    toNNRat he.ne_zero x ≤ 1 ↔ x ≤ 1 := by
  rw [← (toNNRat_strictMono he).le_iff_le, map_one]

/-- The map `toNNReal` is monotone when its base is at least one. -/
theorem toNNReal_monotone {e : ℝ≥0} (he0 : e ≠ 0) (he : 1 ≤ e) : Monotone (toNNReal he0) := by
  intro x y hxy
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hy : y ≠ 0 := fun h ↦ hx (le_antisymm (h ▸ hxy) zero_le)
  rw [toNNReal_neg_apply he0 hx, toNNReal_neg_apply he0 hy]
  exact zpow_le_zpow_right₀ he ((log_le_log hx hy).mpr hxy)

/-- The monoid-with-zero homomorphism `ℤᵐ⁰ → ℝ` sending a nonzero exponent `n` to `e ^ n`: Mathlib's
`WithZeroMulInt.toNNReal` followed by the inclusion of `ℝ≥0` in `ℝ`. -/
def toReal {e : ℝ≥0} (he : e ≠ 0) : ℤᵐ⁰ →*₀ ℝ :=
  NNReal.toRealHom.toMonoidWithZeroHom.comp (toNNReal he)

/-- The value of `toReal` is the value of `toNNReal`, seen in `ℝ`. -/
@[simp]
theorem toReal_apply {e : ℝ≥0} (he : e ≠ 0) (x : ℤᵐ⁰) : toReal he x = toNNReal he x := (rfl)

/-- The value of `toReal` at a nonzero element `x` is `e ^ WithZero.log x`. -/
theorem toReal_apply_of_ne_zero {e : ℝ≥0} (he : e ≠ 0) {x : ℤᵐ⁰} (hx : x ≠ 0) :
    toReal he x = (e : ℝ) ^ log x := by
  rw [toReal_apply, toNNReal_neg_apply he hx, NNReal.coe_zpow]

/-- The map `toReal` is monotone when its base is at least one. -/
theorem toReal_monotone {e : ℝ≥0} (he0 : e ≠ 0) (he : 1 ≤ e) : Monotone (toReal he0) :=
  NNReal.coe_mono.comp (toNNReal_monotone he0 he)

/-- The map `toReal` is strictly increasing when its base is greater than one. -/
theorem toReal_strictMono {e : ℝ≥0} (he : 1 < e) : StrictMono (toReal he.ne_zero) :=
  fun _ _ h ↦ NNReal.coe_lt_coe.mpr (toNNReal_strictMono he h)

end WithZeroMulInt
