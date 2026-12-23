/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Inner-product marginals of a Gaussian measure on a Hilbert space

For a Gaussian measure `μ` on a separable real Hilbert space with mean `m` and covariance form
`covarianceBilin μ`, the image of `μ` under `x ↦ ⟪h, x⟫` is the real Gaussian law
`N(⟪h, m⟫, covarianceBilin μ h h)`. For finitely many vectors `hₖ` that are orthogonal for the
covariance form, the coordinates `⟪hₖ, x⟫` are independent, so the image under
`x ↦ (⟪hₖ, x⟫)ₖ` is the product of these laws.

## Main results

* `ProbabilityTheory.IsGaussian.map_inner`: the one-dimensional marginals.
* `ProbabilityTheory.IsGaussian.map_inner_pi`: the joint law of covariance-orthogonal marginals.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory.IsGaussian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- The image of a Gaussian measure under `x ↦ ⟪h, x⟫` is the real Gaussian law with mean
`⟪h, m⟫`, `m` the mean of the measure, and variance `covarianceBilin μ h h`. -/
theorem map_inner (μ : Measure H) [IsGaussian μ] (h : H) :
    μ.map (fun x ↦ ⟪h, x⟫) =
      gaussianReal ⟪h, ∫ x, x ∂μ⟫ (covarianceBilin μ h h).toNNReal := by
  have hL := IsGaussian.map_eq_gaussianReal (μ := μ) (innerSL ℝ h)
  have hm : ⟪h, ∫ x, x ∂μ⟫ = ∫ x, ⟪h, x⟫ ∂μ := (integral_inner integrable_id h).symm
  rw [covarianceBilin_self memLp_two_id, hm]
  exact hL

/-- **Joint law of covariance-orthogonal marginals.** If the finitely many vectors `hₖ` are
pairwise orthogonal for the covariance form of the Gaussian measure `μ`, the image of `μ` under
`x ↦ (⟪hₖ, x⟫)ₖ` is the product of the real Gaussian laws with means `⟪hₖ, m⟫` and variances
`covarianceBilin μ hₖ hₖ`. -/
theorem map_inner_pi (μ : Measure H) [IsGaussian μ] {κ : Type*} [Fintype κ] {h : κ → H}
    (hh : Pairwise fun k l ↦ covarianceBilin μ (h k) (h l) = 0) :
    μ.map (fun x k ↦ ⟪h k, x⟫) =
      Measure.pi fun k ↦
        gaussianReal ⟪h k, ∫ x, x ∂μ⟫ (covarianceBilin μ (h k) (h k)).toNNReal := by
  have hG : HasGaussianLaw (fun (x : H) k ↦ ⟪h k, x⟫) μ :=
    { isGaussian_map := isGaussian_map (ContinuousLinearMap.pi fun k ↦ innerSL ℝ (h k)) }
  have hi : iIndepFun (fun k (x : H) ↦ ⟪h k, x⟫) μ :=
    hG.iIndepFun_of_covariance_eq_zero fun k l hkl ↦ by
      rw [← covarianceBilin_apply_eq_cov memLp_two_id, hh hkl]
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun k ↦ by fun_prop).1 hi]
  simp_rw [map_inner]

end ProbabilityTheory.IsGaussian
