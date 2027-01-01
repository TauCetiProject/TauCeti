/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Factorial

/-!
# The Poisson mass at a natural mean

For a natural number `n ≥ 1`, the Poisson law of mean `n` gives the point `n` the mass
`e^(-n) n^n / n!`. The upper Stirling bound `n! ≤ e √n (n / e)^n` shows that this mass is at
least `1 / (e √n)`. For the mean `1`, the mass of every point `k` is `e^(-1) / k!`.

## Main statements

* `TauCeti.Probability.poissonMeasure_one_real_singleton`: `Po(1){k} = e^(-1) / k!`.
* `TauCeti.Probability.inv_poissonMeasure_natCast_singleton_le`: for `n ≠ 0`,
  `(Po(n){n})⁻¹ ≤ e √n`.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal Nat

namespace TauCeti.Probability

/-- The Poisson law of mean `1` gives the point `k` the mass `e^(-1) / k!`. -/
theorem poissonMeasure_one_real_singleton (k : ℕ) :
    (poissonMeasure 1).real {k} = exp (-1) / k ! := by
  simp [poissonMeasure_real_singleton]

/-- For `n ≠ 0`, the Poisson law of mean `n` gives the point `n` a mass of at least
`1 / (e √n)`. -/
theorem inv_poissonMeasure_natCast_singleton_le {n : ℕ} (hn : n ≠ 0) :
    (poissonMeasure (n : ℝ≥0) {n})⁻¹ ≤ ENNReal.ofReal (exp 1 * √(n : ℝ)) := by
  have hreal : 1 ≤ exp (-n) * n ^ n / n ! * (exp 1 * √n) := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc (n ! : ℝ) ≤ exp 1 * √n * (n / exp 1) ^ n := factorial_le_exp_one_mul_sqrt_mul_pow hn
      _ = _ := by rw [div_pow, exp_one_pow, exp_neg]; ring
  rw [ENNReal.inv_le_iff_le_mul (fun h ↦ absurd h ENNReal.ofReal_ne_top)
    (fun h ↦ absurd h (measure_ne_top _ _)), poissonMeasure_singleton, NNReal.coe_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.one_le_ofReal.2 hreal

end TauCeti.Probability
