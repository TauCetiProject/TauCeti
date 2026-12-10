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
least `1 / (e √n)`.

## Main statements

* `ProbabilityTheory.inv_poissonMeasure_natCast_singleton_le`: for `n ≠ 0`,
  `(Po(n){n})⁻¹ ≤ e √n`.
-/

public section

open MeasureTheory Real
open scoped NNReal Nat

namespace ProbabilityTheory

/-- For `n ≠ 0`, the Poisson law of mean `n` gives the point `n` a mass of at least
`1 / (e √n)`. -/
theorem inv_poissonMeasure_natCast_singleton_le {n : ℕ} (hn : n ≠ 0) :
    (poissonMeasure (n : ℝ≥0) {n})⁻¹ ≤ ENNReal.ofReal (exp 1 * √(n : ℝ)) := by
  rw [ENNReal.inv_le_iff_le_mul (fun h ↦ absurd h ENNReal.ofReal_ne_top)
    (fun h ↦ absurd h (measure_ne_top _ _)), poissonMeasure_singleton,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by positivity), NNReal.coe_natCast,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  have hfac := factorial_le_exp_one_mul_sqrt_mul_pow hn
  rw [div_pow, exp_one_pow, div_eq_mul_inv _ (exp (n : ℝ)), ← exp_neg] at hfac
  exact hfac.trans_eq (by ring)

end ProbabilityTheory
