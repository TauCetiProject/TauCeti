/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithmic scales `log (x + 2)` and `(1 + r) log (2 + r)`

For `x ≥ 0`, `log (x + 2) ≥ log 2`, and shifting `x` by at most `2` at most doubles
`log (x + 2)`, since `x + 4 ≤ (x + 2)²`. This lets a logarithmic scale `log (|t| + 2)` in a height
`t` absorb a bounded change of height.

For `r ≥ 0`, both `log (2 + r)` and `(1 + r) log (2 + r)` are at least `1 / 2`. These lower
bounds let a constant be absorbed into a multiple of the scale `(1 + r) log (2 + r)` that
measures order-one growth of entire functions: a factor `D ≥ 0` in front of
`exp (C (1 + r) log (2 + r))` costs only `2 D` in the constant.

## Main results

* `Real.log_two_le_log_add_two`: `log 2 ≤ log (x + 2)` for `0 ≤ x`.
* `Real.log_add_two_le_two_mul_log_add_two`: `log (y + 2) ≤ 2 log (x + 2)` for `0 ≤ x` and
  `0 ≤ y ≤ x + 2`.
* `Real.one_half_le_log_two_add`: `1 / 2 ≤ log (2 + r)` for `0 ≤ r`, and
  `Real.one_half_le_log_add_two`, the same bound for the height scale `log (x + 2)`.
* `Real.one_half_le_log_of_two_le`: `1 / 2 ≤ log x` for `2 ≤ x`.
* `Real.one_half_le_one_add_mul_log_two_add`: `1 / 2 ≤ (1 + r) * log (2 + r)` for `0 ≤ r`.
* `Real.one_add_le_exp_one_add_mul_log_two_add`: `1 + r ≤ exp ((1 + r) * log (2 + r))` for `0 ≤ r`.
* `Real.mul_exp_mul_one_add_mul_log_two_add_le`: absorption of a nonnegative factor into the
  exponent.
* `Real.exp_mul_one_add_mul_log_two_add_le_of_le`: `exp (C (1 + r) log (2 + r))` is monotone
  in `C`.
-/

public section

namespace Real

/-- For nonnegative `x`, `log 2 ≤ log (x + 2)`. -/
theorem log_two_le_log_add_two {x : ℝ} (hx : 0 ≤ x) : log 2 ≤ log (x + 2) :=
  log_le_log two_pos (by linarith)

/-- A shift by at most `2` at most doubles `log (· + 2)`: for `0 ≤ x` and `0 ≤ y ≤ x + 2`,
`log (y + 2) ≤ 2 log (x + 2)`, since `y + 2 ≤ x + 4 ≤ (x + 2)²`. -/
theorem log_add_two_le_two_mul_log_add_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hyx : y ≤ x + 2) : log (y + 2) ≤ 2 * log (x + 2) := by
  calc log (y + 2) ≤ log ((x + 2) ^ 2) := log_le_log (by linarith) (by nlinarith)
    _ = 2 * log (x + 2) := by rw [log_pow, Nat.cast_ofNat]

/-- For nonnegative `r`, the logarithm `log (2 + r)` is at least `1 / 2`. -/
theorem one_half_le_log_two_add {r : ℝ} (hr : 0 ≤ r) : (1 / 2 : ℝ) ≤ log (2 + r) := by
  have h2 : (1 / 2 : ℝ) ≤ log 2 := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num
  exact h2.trans (log_le_log (by norm_num) (by linarith))

/-- For nonnegative `x`, the height scale `log (x + 2)` is at least `1 / 2`. -/
theorem one_half_le_log_add_two {x : ℝ} (hx : 0 ≤ x) : (1 / 2 : ℝ) ≤ log (x + 2) := by
  rw [add_comm]
  exact one_half_le_log_two_add hx

/-- For `2 ≤ x`, the logarithm `log x` is at least `1 / 2`. -/
theorem one_half_le_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : (1 / 2 : ℝ) ≤ log x := by
  have h := one_half_le_log_add_two (sub_nonneg.2 hx)
  rwa [sub_add_cancel] at h

/-- A bound for the lower endpoint in logarithmic partial summation with a natural
normalizing factor. This also covers division by zero. -/
theorem two_div_natCast_div_log_two_le (n : ℕ) : (2 : ℝ) / n / log 2 ≤ 4 := by
  by_cases h : n = 0
  · simp [h]
  have hq : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [div_le_iff₀ (log_pos one_lt_two)]
  linarith [div_le_self two_pos.le hq, one_half_le_log_of_two_le (le_refl 2)]

/-- For nonnegative `r`, the growth scale `(1 + r) * log (2 + r)` is at least `1 / 2`. -/
theorem one_half_le_one_add_mul_log_two_add {r : ℝ} (hr : 0 ≤ r) :
    (1 / 2 : ℝ) ≤ (1 + r) * log (2 + r) := by
  have hL := one_half_le_log_two_add hr
  nlinarith

/-- For `0 ≤ r`, `1 + r` is dominated by `exp ((1 + r) * log (2 + r))` with unit constant. -/
theorem one_add_le_exp_one_add_mul_log_two_add {r : ℝ} (hr : 0 ≤ r) :
    1 + r ≤ exp ((1 + r) * log (2 + r)) := by
  have hpos : 0 < 2 + r := by linarith
  calc
    1 + r ≤ 2 + r := by linarith
    _ = exp (log (2 + r)) := (exp_log hpos).symm
    _ ≤ exp ((1 + r) * log (2 + r)) :=
      exp_le_exp.mpr (le_mul_of_one_le_left (log_nonneg (by linarith)) (by linarith))

/-- A nonnegative factor `D` in front of `exp (C (1 + r) log (2 + r))` is absorbed by enlarging
the constant to `C + 2 D`. -/
theorem mul_exp_mul_one_add_mul_log_two_add_le {C D r : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) :
    D * exp (C * (1 + r) * log (2 + r)) ≤ exp ((C + 2 * D) * (1 + r) * log (2 + r)) := by
  have hW := one_half_le_one_add_mul_log_two_add hr
  calc
    D * exp (C * (1 + r) * log (2 + r)) ≤ exp D * exp (C * (1 + r) * log (2 + r)) := by
      gcongr
      linarith [add_one_le_exp D]
    _ = exp (D + C * (1 + r) * log (2 + r)) := (exp_add _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by nlinarith)

/-- For `r ≥ 0`, the scale `exp (C (1 + r) log (2 + r))` is monotone in the constant `C`. -/
theorem exp_mul_one_add_mul_log_two_add_le_of_le {A B r : ℝ} (hAB : A ≤ B) (hr : 0 ≤ r) :
    exp (A * (1 + r) * log (2 + r)) ≤ exp (B * (1 + r) * log (2 + r)) := by
  have hL := one_half_le_log_two_add hr
  refine exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact mul_le_mul_of_nonneg_right hAB (by linarith)

end Real
