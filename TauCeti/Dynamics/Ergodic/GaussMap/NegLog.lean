/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.GaussMap.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.NegLogDivOneAdd

/-!
# The Gauss integral of the negative logarithm

The function `x ↦ -log x` is integrable for the Gauss measure `μ_G`, and
`∫ -log x dμ_G = π ^ 2 / (12 log 2)`. The Gauss measure is Lebesgue measure on `(0, 1]` with
density `1 / ((1 + x) log 2)`, so the integral is `1 / log 2` times
`∫₀¹ -log x / (1 + x) dx = π ^ 2 / 12` (`TauCeti.integral_neg_log_div_one_add`).

## Main statements

* `TauCeti.integrable_neg_log_gaussMeasure`: `x ↦ -log x` is `μ_G`-integrable.
* `TauCeti.integral_neg_log_gaussMeasure`: `∫ -log x dμ_G = π ^ 2 / (12 log 2)`.

## References

* Daniel Glasscock, Claire Merriman, Donald Robertson and Clifford Smyth, *Ergodic Theory with
  Applications to Continued Fractions*, UNCG summer school, 18-22 May 2020, final author notes,
  Lesson 9 and problem 2.4 (physical pp. 45-49, printed pp. 42-46).
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- On `(0, 1]`, the Gauss density times `-log x` is `-log x / (1 + x) / log 2`. -/
private theorem eqOn_gaussDensity_smul_neg_log :
    EqOn (fun x : ℝ ↦ (ENNReal.ofReal (1 / ((1 + x) * log 2))).toReal • -log x)
      (fun x ↦ -log x / (1 + x) / log 2) (Ioc 0 1) := fun x hx ↦ by
  dsimp only
  rw [ENNReal.toReal_ofReal (one_div_nonneg.2 (mul_nonneg (by linarith [hx.1])
    (log_nonneg one_le_two))), smul_eq_mul, one_div, mul_inv]
  ring

/-- **Integrability of the negative logarithm for the Gauss measure.** The function
`x ↦ -log x` is integrable for the Gauss measure `μ_G`. -/
theorem integrable_neg_log_gaussMeasure : Integrable (fun x : ℝ ↦ -log x) gaussMeasure := by
  rw [gaussMeasure_def, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine IntegrableOn.congr_fun ?_ eqOn_gaussDensity_smul_neg_log.symm measurableSet_Ioc
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    intervalIntegrable_neg_log_div_one_add).div_const (log 2)

/-- **Evaluation of the Gauss logarithmic observable.**
`∫ -log x dμ_G = π ^ 2 / (12 log 2)`. -/
theorem integral_neg_log_gaussMeasure : ∫ x, -log x ∂gaussMeasure = π ^ 2 / (12 * log 2) := by
  rw [gaussMeasure_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    setIntegral_congr_fun measurableSet_Ioc eqOn_gaussDensity_smul_neg_log, integral_div,
    ← intervalIntegral.integral_of_le zero_le_one, integral_neg_log_div_one_add, div_div]

end TauCeti
