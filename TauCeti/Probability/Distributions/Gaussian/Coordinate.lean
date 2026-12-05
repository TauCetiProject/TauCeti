/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian laws on coordinate space

A Gaussian vector indexed by a finite type `ι` is a random point of `ι → ℝ`. This file reads
Mathlib's `multivariateGaussian` on `EuclideanSpace ℝ ι` in coordinates, as the law
`TauCeti.Probability.gaussianLaw μ S` with mean `μ` and covariance `S`.

## Main definitions

* `TauCeti.Probability.gaussianLaw μ S` — the Gaussian law `N(μ, S)` on `ι → ℝ`.

## Main results

* `TauCeti.Probability.map_toLp_gaussianLaw` — reading `N(μ, S)` in `EuclideanSpace ℝ ι` gives
  `multivariateGaussian`;
* `TauCeti.Probability.integral_eval_gaussianLaw` and
  `TauCeti.Probability.covariance_eval_gaussianLaw` — the coordinate means and covariances
  of `N(μ, S)`;
* `TauCeti.Probability.gaussianLaw_zero_right` — `N(μ, 0)` is the point mass at `μ`;
* `TauCeti.Probability.gaussianLaw_eq_withDensity` — the density of `N(μ, S)` on `ι → ℝ` for
  positive definite `S`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Gaussian law** `N(μ, S)` on `ι → ℝ`: Mathlib's `multivariateGaussian` on
`EuclideanSpace ℝ ι`, read in coordinates. As for `multivariateGaussian`, it is the point mass at
`μ` when `S` is not positive semidefinite. -/
def gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp

/-- The defining formula of `TauCeti.Probability.gaussianLaw`. -/
theorem gaussianLaw_def (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    gaussianLaw μ S = (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp :=
  (rfl)

instance (μ : ι → ℝ) (S : Matrix ι ι ℝ) : IsGaussian (gaussianLaw μ S) :=
  isGaussian_map_equiv (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ)

/-- Reading a vector of law `N(μ, S)` on `ι → ℝ` in `EuclideanSpace ℝ ι` gives
`multivariateGaussian`. -/
@[simp]
theorem map_toLp_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    (gaussianLaw μ S).map (WithLp.toLp 2) = multivariateGaussian (WithLp.toLp 2 μ) S := by
  rw [gaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop),
    show WithLp.toLp 2 ∘ WithLp.ofLp = id from funext (WithLp.toLp_ofLp 2), Measure.map_id]

/-- Each coordinate of `N(μ, S)` has as mean the matching coordinate of `μ`. No hypothesis on
`S` is needed. -/
@[simp]
theorem integral_eval_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂gaussianLaw μ S = μ i := by
  rw [gaussianLaw_def, integral_map (by fun_prop) (continuous_apply i).aestronglyMeasurable]
  exact integral_eval_multivariateGaussian _ S i

/-- For positive semidefinite `S`, the coordinates `x i` and `x j` of `N(μ, S)` have covariance
`S i j`. -/
theorem covariance_eval_gaussianLaw (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i j : ι) : cov[fun x ↦ x i, fun x ↦ x j; gaussianLaw μ S] = S i j := by
  rw [gaussianLaw_def, covariance_map (continuous_apply i).aestronglyMeasurable
    (continuous_apply j).aestronglyMeasurable (by fun_prop)]
  exact covariance_eval_multivariateGaussian hS i j

/-- The Gaussian law with zero covariance is the point mass at its mean. -/
@[simp]
theorem gaussianLaw_zero_right (μ : ι → ℝ) : gaussianLaw μ 0 = Measure.dirac μ := by
  rw [gaussianLaw_def, multivariateGaussian_zero_right, Measure.map_dirac' (by fun_prop)]

/-- **The density of a nondegenerate Gaussian law on `ι → ℝ`.** For positive definite `S`,
`N(μ, S)` is Lebesgue measure with density
`(2π)^{-n/2} (det S)^{-1/2} exp(-(x - μ)ᵀ S⁻¹ (x - μ) / 2)`, where `n = card ι`. -/
theorem gaussianLaw_eq_withDensity (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianLaw μ S = volume.withDensity fun x ↦ ENNReal.ofReal
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        exp (-((x - μ) ⬝ᵥ S⁻¹ *ᵥ (x - μ)) / 2)) := by
  have hvol : (volume : Measure (EuclideanSpace ℝ ι)).map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm =
      volume :=
    (PiLp.volume_preserving_ofLp ι).map_eq
  rw [gaussianLaw_def, multivariateGaussian_eq_withDensity hS, ← MeasurableEquiv.coe_toLp_symm,
    MeasurableEquiv.map_withDensity, hvol]
  congr 1
  funext x
  have hinner : ⟪WithLp.toLp 2 x - WithLp.toLp 2 μ,
      S⁻¹.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 μ)⟫ = (x - μ) ⬝ᵥ S⁻¹ *ᵥ (x - μ) := by
    rw [← WithLp.toLp_sub, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.toLpLin_apply, dotProduct_comm]
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply, multivariateGaussianPDF_def,
    multivariateGaussianPDFReal_def, hinner]

end TauCeti.Probability
