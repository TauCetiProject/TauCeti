/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.RandomSums.ExpSquare

/-!
# Moments of a standard Gaussian modulus

For a real or circular complex standard Gaussian `g`, the `Lᵖ` norm of `g` is at most `√(p - 1)`
for `p ≥ 2`, with equality at `p = 2`. The square-root growth gives logarithmic factors in
comparisons of Gaussian sums with sign or phase sums.

This is the one-term case of the hypercontractive moment bounds for Gaussian sums,
`ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_gaussianReal_le_sqrt_mul` and
`ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_properComplexGaussianScalar_le_sqrt_mul`.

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

/-- A standard real or circular complex Gaussian has `Lᵖ` norm at most `√(p - 1)` for `p ≥ 2`. -/
theorem IsStandardGaussianLaw.eLpNorm_id_le_sqrt_sub_one (hν : IsStandardGaussianLaw ν)
    (hp : 2 ≤ p) : eLpNorm id (.ofReal p) ν ≤ ENNReal.ofReal √(p - 1) := by
  have := hν.isProbabilityMeasure
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · let e := RCLike.realLinearIsometryEquiv hI
    have hlaw : HasLaw e (gaussianReal 0 1) ν := by
      refine ⟨e.continuous.aemeasurable, ?_⟩
      have heq : (e : 𝕜 → ℝ) = RCLike.realRingEquiv hI := by
        funext z
        simp [e]
      rw [heq]
      exact isStandardGaussianLaw_iff_eq_gaussianReal.mp
        (hν.map_ringEquiv (RCLike.realRingEquiv hI) (by simp))
    have he (r : ℝ≥0∞) : eLpNorm e r ν = eLpNorm id r ν := e.eLpNorm_comp id r ν
    have h := iIndepFun.of_subsingleton.eLpNorm_sum_smul_gaussianReal_le_sqrt_mul
      (g := fun _ : Unit ↦ e) (fun _ ↦ hlaw) one_lt_two hp (fun _ ↦ (1 : ℝ))
    simpa [he, hν.eLpNorm_id_two, show (2 : ℝ) - 1 = 1 by norm_num] using h
  · let e := RCLike.complexLinearIsometryEquiv hI
    have hlaw : HasLaw e properComplexGaussianScalar ν :=
      ⟨e.continuous.aemeasurable, hν.map_complexLinearIsometryEquiv hI⟩
    have he (r : ℝ≥0∞) : eLpNorm e r ν = eLpNorm id r ν := e.eLpNorm_comp id r ν
    have h := iIndepFun.of_subsingleton.eLpNorm_sum_smul_properComplexGaussianScalar_le_sqrt_mul
      (γ := fun _ : Unit ↦ e) (fun _ ↦ hlaw) one_lt_two hp (fun _ ↦ (1 : ℂ))
    simpa [he, hν.eLpNorm_id_two, show (2 : ℝ) - 1 = 1 by norm_num] using h

end MeasureTheory.Measure
