/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Canonical parametrization of multivariate Gaussians

The canonical parametrization used for Gaussian Markov random fields expresses the density
as proportional to `exp (-(x ⬝ᵥ Q *ᵥ x) / 2 + b ⬝ᵥ x)`, where `Q` is the precision matrix.

* `gaussianLaw` is the Gaussian law `N(μ, S)` on coordinate space, and `gaussianLaw_map_toLp`
  and `hasLaw_toLp_gaussianLaw` identify it with `multivariateGaussian` on Euclidean space.
* `hasLaw_toLp_sub_gaussianLaw`: the centered coordinates have the law `N(0, S)`.
* `integral_eval_gaussianLaw` and `covariance_eval_gaussianLaw`: the coordinates have means
  `μ i` and, for positive semidefinite `S`, covariances `S i j`.
* `gaussianLaw_of_not_posSemidef` and `gaussianLaw_inv_of_not_posDef`: the degenerate cases are
  point masses at the mean.
* `gaussianCanonical` defines the probability law on coordinate space;
  `gaussianCanonical_eq_gaussianLaw` identifies it with `gaussianLaw (Q⁻¹ *ᵥ b) Q⁻¹`.
* `gaussianCanonical_map_toLp` identifies the same law on Euclidean space.
* `gaussianCanonical_eq_withDensity` gives the normalized Lebesgue density for positive-definite
  precision.

## References

* Håvard Rue and Leonhard Held, *Gaussian Markov Random Fields: Theory and Applications*,
  Chapman & Hall/CRC (2005), Definition 2.2.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian law `N(μ, S)` on coordinate space: Mathlib's `multivariateGaussian` on
`EuclideanSpace ℝ ι`, read in coordinates. For `S` not positive semidefinite it is
`Measure.dirac μ`. -/
noncomputable def gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp

/-- Unfolding lemma for `gaussianLaw`. -/
theorem gaussianLaw_def (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    gaussianLaw μ S = (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp :=
  (rfl)

/-- The coordinate law `gaussianLaw μ S` is a probability measure for every `μ` and `S`. -/
instance isProbabilityMeasure_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    IsProbabilityMeasure (gaussianLaw μ S) := by
  rw [gaussianLaw]
  exact (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_ofLp 2 _).aemeasurable).2
    inferInstance

/-- Passing from coordinates to Euclidean space recovers the underlying
`multivariateGaussian`. -/
@[simp]
theorem gaussianLaw_map_toLp (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    (gaussianLaw μ S).map (WithLp.toLp 2) = multivariateGaussian (WithLp.toLp 2 μ) S := by
  rw [gaussianLaw, ← MeasurableEquiv.coe_toLp 2 (ι → ℝ),
    ← MeasurableEquiv.coe_toLp_symm 2 (ι → ℝ), MeasurableEquiv.map_map_symm]

/-- Under `gaussianLaw μ S`, passing to Euclidean space gives a random vector with law
`multivariateGaussian (toLp μ) S`. -/
theorem hasLaw_toLp_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    HasLaw (WithLp.toLp 2) (multivariateGaussian (WithLp.toLp 2 μ) S) (gaussianLaw μ S) :=
  ⟨by fun_prop, gaussianLaw_map_toLp μ S⟩

/-- The centered coordinates of `N(μ, S)` have the law `N(0, S)` on Euclidean space. -/
theorem hasLaw_toLp_sub_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    HasLaw (fun x : ι → ℝ ↦ WithLp.toLp 2 (x - μ)) (multivariateGaussian 0 S)
      (gaussianLaw μ S) := by
  have he : (fun x : ι → ℝ ↦ WithLp.toLp 2 (x - μ)) = (-WithLp.toLp 2 μ + ·) ∘ WithLp.toLp 2 := by
    funext x
    ext i
    simp [sub_eq_neg_add]
  rw [he]
  refine ⟨by fun_prop, ?_⟩
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianLaw_map_toLp,
    map_const_add_multivariateGaussian, neg_add_cancel]

/-- Each coordinate of `N(μ, S)` has mean `μ i`, for every `S`. -/
@[simp]
theorem integral_eval_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂gaussianLaw μ S = μ i := by
  simpa using (hasLaw_toLp_gaussianLaw μ S).integral_comp
    (f := fun y : EuclideanSpace ℝ ι ↦ y i) (by fun_prop)

/-- For positive semidefinite `S`, the coordinates of `N(μ, S)` have covariances `S i j`. -/
theorem covariance_eval_gaussianLaw (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i j : ι) : cov[fun x ↦ x i, fun x ↦ x j; gaussianLaw μ S] = S i j := by
  simpa using (hasLaw_toLp_gaussianLaw μ S).covariance_fun_comp
    (f := fun y : EuclideanSpace ℝ ι ↦ y i) (g := fun y ↦ y j) (by fun_prop) (by fun_prop) |>.trans
      (covariance_eval_multivariateGaussian hS i j)

/-- The coordinate law `gaussianLaw μ S` is the point mass at `μ` when `S` is not positive
semidefinite. -/
theorem gaussianLaw_of_not_posSemidef (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : ¬S.PosSemidef) :
    gaussianLaw μ S = Measure.dirac μ := by
  rw [gaussianLaw_def, multivariateGaussian_of_not_posSemidef _ hS,
    Measure.map_dirac' (WithLp.measurable_ofLp 2 _)]

/-- If `Q` is not positive definite, then `Q⁻¹` is either `0` (for singular `Q`) or not positive
semidefinite, so in both cases `gaussianLaw μ Q⁻¹` is the point mass at `μ`. -/
theorem gaussianLaw_inv_of_not_posDef (μ : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : ¬Q.PosDef) :
    gaussianLaw μ Q⁻¹ = Measure.dirac μ := by
  by_cases hdet : IsUnit Q.det
  · refine gaussianLaw_of_not_posSemidef μ fun h ↦ hQ ?_
    simpa [Matrix.nonsing_inv_nonsing_inv Q hdet] using
      ((h.posDef_iff_isUnit).2 (Matrix.isUnit_nonsing_inv_det Q hdet |>
        (Matrix.isUnit_iff_isUnit_det _).2)).inv
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, gaussianLaw_def,
      multivariateGaussian_zero_right, Measure.map_dirac' (WithLp.measurable_ofLp 2 _)]

/-- For positive-definite precision `Q`, the canonical Gaussian law on coordinate space has
mean `Q⁻¹ *ᵥ b` and covariance matrix `Q⁻¹`. For singular `Q`, it is `Measure.dirac 0`.
If `Q⁻¹` is not positive semidefinite, it is `Measure.dirac (Q⁻¹ *ᵥ b)`. -/
noncomputable def gaussianCanonical (b : ι → ℝ) (Q : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  gaussianLaw (Q⁻¹ *ᵥ b) Q⁻¹

/-- The canonical law `N_C(b, Q)` is the Gaussian law `N(Q⁻¹ b, Q⁻¹)`. -/
theorem gaussianCanonical_eq_gaussianLaw (b : ι → ℝ) (Q : Matrix ι ι ℝ) :
    gaussianCanonical b Q = gaussianLaw (Q⁻¹ *ᵥ b) Q⁻¹ :=
  (rfl)

/-- The coordinate law `gaussianCanonical b Q` is a probability measure for every `b` and `Q`. -/
instance isProbabilityMeasure_gaussianCanonical (b : ι → ℝ) (Q : Matrix ι ι ℝ) :
    IsProbabilityMeasure (gaussianCanonical b Q) := by
  rw [gaussianCanonical_eq_gaussianLaw]
  infer_instance

/-- Passing from coordinates to Euclidean space recovers the underlying
`multivariateGaussian`. -/
@[simp]
theorem gaussianCanonical_map_toLp (b : ι → ℝ) (Q : Matrix ι ι ℝ) :
    (gaussianCanonical b Q).map (WithLp.toLp 2) =
      multivariateGaussian (WithLp.toLp 2 (Q⁻¹ *ᵥ b)) Q⁻¹ :=
  gaussianLaw_map_toLp _ _

private theorem neg_inner_sub_inv_mulVec_div_two_eq {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (hunit : IsUnit Q.det) (b x : ι → ℝ) :
    -⟪WithLp.toLp 2 x - WithLp.toLp 2 (Q⁻¹ *ᵥ b),
      (Q⁻¹)⁻¹.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 (Q⁻¹ *ᵥ b))⟫ / 2 =
      -(b ⬝ᵥ Q⁻¹ *ᵥ b) / 2 + (-(x ⬝ᵥ Q *ᵥ x) / 2 + b ⬝ᵥ x) := by
  have hquad : (x - Q⁻¹ *ᵥ b) ⬝ᵥ (Q⁻¹)⁻¹ *ᵥ (x - Q⁻¹ *ᵥ b) =
      x ⬝ᵥ Q *ᵥ x + 2 * -(b ⬝ᵥ x) + b ⬝ᵥ Q⁻¹ *ᵥ b := by
    simpa only [mulVec_neg, ← sub_eq_add_neg, dotProduct_neg, neg_dotProduct, neg_neg,
      dotProduct_comm x b, nonsing_inv_nonsing_inv Q hunit] using
      hQ.inv.add_mulVec_dotProduct_inv_mulVec_add_mulVec (isUnit_nonsing_inv_det Q hunit) x (-b)
  rw [← WithLp.toLp_sub, real_inner_comm, inner_toEuclideanLin_toLp_eq_dotProduct_mulVec, hquad]
  ring

/-- For positive-definite precision `Q`, `gaussianCanonical b Q` has the canonical
Lebesgue density (Rue–Held, Definition 2.2, p. 27, with the normalizing constant explicit). -/
theorem gaussianCanonical_eq_withDensity (b : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    gaussianCanonical b Q = volume.withDensity fun x ↦ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.sqrt Q.det *
        Real.exp (-(b ⬝ᵥ Q⁻¹ *ᵥ b) / 2) * Real.exp (-(x ⬝ᵥ Q *ᵥ x) / 2 + b ⬝ᵥ x)) := by
  apply (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective
  have hvolume : (volume : Measure (ι → ℝ)).map (MeasurableEquiv.toLp 2 (ι → ℝ)) = volume :=
    (PiLp.volume_preserving_toLp ι).map_eq
  rw [MeasurableEquiv.coe_toLp, gaussianCanonical_map_toLp]
  rw [multivariateGaussian_eq_withDensity hQ.inv, ← MeasurableEquiv.coe_toLp 2 (ι → ℝ),
    MeasurableEquiv.map_withDensity, hvolume]
  congr 1
  funext y
  obtain ⟨x, rfl⟩ := (MeasurableEquiv.toLp 2 (ι → ℝ)).surjective y
  rw [MeasurableEquiv.symm_apply_apply]
  simp only [MeasurableEquiv.toLp_apply, multivariateGaussianPDF_def,
    multivariateGaussianPDFReal_def]
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr (ne_of_gt hQ.det_pos)
  have hdet : Q⁻¹.det ^ (-(1 : ℝ) / 2) = Real.sqrt Q.det := by
    -- Inverting the determinant reverses the sign of the exponent.
    rw [det_nonsing_inv, Ring.inverse_eq_inv, neg_div, Real.rpow_neg_eq_inv_rpow, inv_inv,
      Real.sqrt_eq_rpow]
  simp only [hdet, neg_inner_sub_inv_mulVec_div_two_eq hQ.isHermitian.isSymm hunit b x,
    Real.exp_add, mul_assoc]

end TauCeti.Probability
