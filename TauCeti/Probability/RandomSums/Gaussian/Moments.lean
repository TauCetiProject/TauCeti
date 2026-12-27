/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Moments of a standard Gaussian modulus

For a real or circular complex standard Gaussian `g`, the `Lᵖ` norm of `g` is at most `√(p - 1)`
for `p ≥ 2`, with equality at `p = 2`. The square-root growth gives logarithmic factors in
comparisons of Gaussian sums with sign or phase sums.

The proof uses the gamma law of the squared modulus
(`MeasureTheory.Measure.IsStandardGaussianLaw.map_norm_sq`) and log-convexity of the Gamma
function.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.2, pp. 82–85.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}
  {p : ℝ}

private theorem integral_norm_rpow_eq_gamma (hν : IsStandardGaussianLaw ν) (p : ℝ) :
    ∫ z, ‖z‖ ^ p ∂ν = ∫ x, x ^ (p / 2) ∂gammaMeasure
      ((1 + ‖(RCLike.I : 𝕜)‖) / 2) ((1 + ‖(RCLike.I : 𝕜)‖) / 2) := by
  rw [← hν.map_norm_sq, integral_map (by fun_prop) (by fun_prop)]
  simp only [Real.sq_rpow_div_two (norm_nonneg _)]

/-- A standard real or circular complex Gaussian has `Lᵖ` norm at most `√(p - 1)` for `p ≥ 2`. -/
theorem IsStandardGaussianLaw.eLpNorm_id_le_sqrt_sub_one (hν : IsStandardGaussianLaw ν)
    (hp : 2 ≤ p) : eLpNorm id (.ofReal p) ν ≤ ENNReal.ofReal √(p - 1) := by
  let c := (1 + ‖(RCLike.I : 𝕜)‖) / 2
  have hc : 1 / 2 ≤ c := by unfold c; linarith [norm_nonneg (RCLike.I : 𝕜)]
  have hc₀ : 0 < c := by linarith
  have hp₀ : 0 < p := by linarith
  have h : (c + p / 2 - 1) / c ≤ p - 1 := by
    rw [div_le_iff₀ hc₀]
    nlinarith
  have hm : ∫ x, x ^ (p / 2) ∂gammaMeasure c c ≤ (p - 1) ^ (p / 2) := by
    rw [integral_rpow_gammaMeasure hc₀ hc₀ (by linarith), mul_div_assoc]
    calc
      _ ≤ c ^ (-(p / 2)) * (c + p / 2 - 1) ^ (p / 2) :=
        mul_le_mul_of_nonneg_left (Gamma_add_div_Gamma_le_rpow_of_one_le hc₀ (by linarith))
          (by positivity)
      _ = ((c + p / 2 - 1) / c) ^ (p / 2) := by
        rw [Real.div_rpow (by linarith) hc₀.le, Real.rpow_neg hc₀.le, ← div_eq_inv_mul]
      _ ≤ _ := Real.rpow_le_rpow (div_nonneg (by linarith) hc₀.le) h (by positivity)
  rw [(hν.memLp_id ENNReal.ofReal_ne_top).eLpNorm_eq_integral_rpow_norm (by positivity)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp₀.le]
  simp only [id_eq]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    ((integral_norm_rpow_eq_gamma hν p).trans_le hm) (by positivity : 0 ≤ p⁻¹)).trans_eq ?_)
  rw [Real.rpow_div_two_eq_sqrt _ (by linarith : 0 ≤ p - 1),
    Real.rpow_rpow_inv (sqrt_nonneg _) hp₀.ne']

end MeasureTheory.Measure
