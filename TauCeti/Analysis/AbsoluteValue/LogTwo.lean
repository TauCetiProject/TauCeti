/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The binary logarithm of an absolute value

For a real absolute value `v` on a semiring, `AbsoluteValue.logTwo v x` is `log₂ v(x)` in
`WithBot ℝ`, with the value `⊥` at `x = 0`. In contrast with `Real.logb 2 (v x)`, whose value at
`0` is `0`, it is additive on all products and strictly monotone in `v x`.

## Main definitions

* `AbsoluteValue.logTwo`: `log₂ v(x)`, as an element of `WithBot ℝ`.

## Main results

* `AbsoluteValue.logTwo_mul`: `log₂ v(x * y) = log₂ v(x) + log₂ v(y)`.
* `AbsoluteValue.logTwo_le_logTwo_iff`, `AbsoluteValue.logTwo_lt_logTwo_iff`: comparison of two
  values.
* `AbsoluteValue.coe_lt_logTwo_iff`, `AbsoluteValue.logTwo_le_coe_iff`: comparison of a value with a
  real number.
-/

public section

noncomputable section

namespace AbsoluteValue

variable {R : Type*} [Semiring R] (v : AbsoluteValue R ℝ)

/-- `log₂ v(x)` in `ℝ ∪ {-∞}`, with the value `⊥` at `0`. -/
def logTwo (x : R) : WithBot ℝ :=
  if v x = 0 then ⊥ else ((Real.logb 2 (v x) : ℝ) : WithBot ℝ)

variable {v} {x y : R}

theorem logTwo_of_ne_zero (hx : x ≠ 0) : v.logTwo x = ((Real.logb 2 (v x) : ℝ) : WithBot ℝ) := by
  simp [logTwo, hx]

@[simp]
theorem logTwo_eq_bot_iff : v.logTwo x = ⊥ ↔ x = 0 := by
  by_cases hx : x = 0 <;> simp [logTwo, hx]

@[simp]
theorem logTwo_zero : v.logTwo 0 = ⊥ :=
  logTwo_eq_bot_iff.2 rfl

@[simp]
theorem logTwo_one [Nontrivial R] : v.logTwo 1 = 0 := by
  simp [logTwo_of_ne_zero]

@[simp]
theorem logTwo_mul (x y : R) : v.logTwo (x * y) = v.logTwo x + v.logTwo y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hxy : x * y ≠ 0 := v.ne_zero_iff.1 (by simp [hx, hy])
  rw [logTwo_of_ne_zero hx, logTwo_of_ne_zero hy, logTwo_of_ne_zero hxy, map_mul,
    Real.logb_mul (v.ne_zero hx) (v.ne_zero hy), WithBot.coe_add]

/-- A real number `t` lies below `log₂ v(x)` exactly when `2 ^ t < v(x)`. -/
theorem coe_lt_logTwo_iff {t : ℝ} : (t : WithBot ℝ) < v.logTwo x ↔ (2 : ℝ) ^ t < v x := by
  by_cases hx : x = 0
  · simp [hx, (Real.rpow_pos_of_pos two_pos t).not_gt]
  · rw [logTwo_of_ne_zero hx, WithBot.coe_lt_coe, Real.lt_logb_iff_rpow_lt one_lt_two (v.pos hx)]

/-- `log₂ v(x)` is at most a real number `t` exactly when `v(x) ≤ 2 ^ t`. -/
theorem logTwo_le_coe_iff {t : ℝ} : v.logTwo x ≤ (t : WithBot ℝ) ↔ v x ≤ (2 : ℝ) ^ t :=
  le_iff_le_iff_lt_iff_lt.2 coe_lt_logTwo_iff

@[simp]
theorem logTwo_le_logTwo_iff : v.logTwo x ≤ v.logTwo y ↔ v x ≤ v y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy, hx, (v.pos hx).not_ge]
  rw [logTwo_of_ne_zero hx, logTwo_of_ne_zero hy, WithBot.coe_le_coe,
    Real.logb_le_logb one_lt_two (v.pos hx) (v.pos hy)]

@[simp]
theorem logTwo_lt_logTwo_iff : v.logTwo x < v.logTwo y ↔ v x < v y :=
  lt_iff_lt_of_le_iff_le logTwo_le_logTwo_iff

end AbsoluteValue
