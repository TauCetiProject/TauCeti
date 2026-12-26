/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import TauCeti.Algebra.Order.Field.OneAddInvPow

/-!
# The strict bound `(1 + 1 / n) ^ n < e`

Mathlib's `Real.one_add_inv_pow_le_exp` bounds `(1 + 1 / n) ^ n` by `e`. This file proves the
bound is strict for every natural number `n`, from `1 + x < exp x` for `x ≠ 0`
(`Real.add_one_lt_exp`) at `x = 1 / n`. Taking reciprocals, `1 / e < (n / (n + 1)) ^ n`.

## Main results

* `Real.one_add_inv_pow_lt_exp`: `(1 + 1 / n) ^ n < e` for every natural number `n`.
* `Real.exp_neg_one_lt_div_add_one_pow`: `1 / e < (n / (n + 1)) ^ n` for every natural number `n`.
-/

public section

namespace Real

/-- For every natural number `n`, `(1 + 1 / n) ^ n < e`. At `n = 0` the left side is `1`. -/
theorem one_add_inv_pow_lt_exp {n : ℕ} : (1 + (n : ℝ)⁻¹) ^ n < exp 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero]
    exact one_lt_exp_iff.2 one_pos
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hbase : 1 + (n : ℝ)⁻¹ < exp (n : ℝ)⁻¹ := by
    linarith [add_one_lt_exp (inv_ne_zero hn')]
  have hpow : exp (n : ℝ)⁻¹ ^ n = exp 1 := by
    rw [← exp_natCast_mul, mul_inv_cancel₀ hn']
  calc (1 + (n : ℝ)⁻¹) ^ n < exp (n : ℝ)⁻¹ ^ n := pow_lt_pow_left₀ hbase (by positivity) hn
    _ = exp 1 := hpow

/-- For every natural number `n`, `1 / e < (n / (n + 1)) ^ n`. At `n = 0` the right side is `1`. -/
theorem exp_neg_one_lt_div_add_one_pow (n : ℕ) : exp (-1) < ((n : ℝ) / (n + 1)) ^ n := by
  rw [TauCeti.div_add_one_pow_eq_inv, exp_neg]
  exact inv_strictAnti₀ (by positivity) one_add_inv_pow_lt_exp

end Real
