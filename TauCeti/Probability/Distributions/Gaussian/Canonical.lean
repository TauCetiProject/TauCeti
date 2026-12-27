/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Coordinate.Basic

import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Canonical parametrization of multivariate Gaussians

The canonical parametrization used for Gaussian Markov random fields expresses the density
as proportional to `exp (-(x ⬝ᵥ Q *ᵥ x) / 2 + b ⬝ᵥ x)`, where `Q` is the precision matrix.

* `gaussianCanonical` defines the probability law on coordinate space.
* `gaussianCanonical_map_toLp` identifies the same law on Euclidean space.
* `gaussianCanonical_eq_withDensity` gives the normalized Lebesgue density for positive-definite
  precision.
* `gaussianCanonical_eq_gaussianLaw` identifies `gaussianCanonical b Q` with the coordinate
  Gaussian law `gaussianLaw (Q⁻¹ *ᵥ b) Q⁻¹`, and `gaussianLaw_inv_eq_gaussianCanonical` goes
  back; through it `gaussianCanonical b Q` is Gaussian, has coordinate means
  `integral_eval_gaussianCanonical` and, for positive-definite `Q`, coordinate covariances
  `covariance_eval_gaussianCanonical`.

## References

* Håvard Rue and Leonhard Held, *Gaussian Markov Random Fields: Theory and Applications*,
  Chapman & Hall/CRC (2005), Definition 2.2.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For positive-definite precision `Q`, the canonical Gaussian law on coordinate space has
mean `Q⁻¹ *ᵥ b` and covariance matrix `Q⁻¹`. For singular `Q`, it is `Measure.dirac 0`.
If `Q⁻¹` is not positive semidefinite, it is `Measure.dirac (Q⁻¹ *ᵥ b)`. -/
noncomputable def gaussianCanonical (b : ι → ℝ) (Q : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  gaussianLaw (Q⁻¹ *ᵥ b) Q⁻¹

/-- The canonical Gaussian law `N_C(b, Q)` is the Gaussian law `N(Q⁻¹ b, Q⁻¹)`. -/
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
  map_toLp_gaussianLaw _ _

private theorem neg_dotProduct_sub_inv_mulVec_div_two_eq {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (hunit : IsUnit Q.det) (b x : ι → ℝ) :
    -((x - Q⁻¹ *ᵥ b) ⬝ᵥ (Q⁻¹)⁻¹ *ᵥ (x - Q⁻¹ *ᵥ b)) / 2 =
      -(b ⬝ᵥ Q⁻¹ *ᵥ b) / 2 + (-(x ⬝ᵥ Q *ᵥ x) / 2 + b ⬝ᵥ x) := by
  have hquad : (x - Q⁻¹ *ᵥ b) ⬝ᵥ (Q⁻¹)⁻¹ *ᵥ (x - Q⁻¹ *ᵥ b) =
      x ⬝ᵥ Q *ᵥ x + 2 * -(b ⬝ᵥ x) + b ⬝ᵥ Q⁻¹ *ᵥ b := by
    simpa only [mulVec_neg, ← sub_eq_add_neg, dotProduct_neg, neg_dotProduct, neg_neg,
      dotProduct_comm x b, nonsing_inv_nonsing_inv Q hunit] using
      hQ.inv.add_mulVec_dotProduct_inv_mulVec_add_mulVec (isUnit_nonsing_inv_det Q hunit) x (-b)
  rw [hquad]
  ring

/-- For positive-definite precision `Q`, `gaussianCanonical b Q` has the canonical
Lebesgue density (Rue–Held, Definition 2.2, p. 27, with the normalizing constant explicit). -/
theorem gaussianCanonical_eq_withDensity (b : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    gaussianCanonical b Q = volume.withDensity fun x ↦ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.sqrt Q.det *
        Real.exp (-(b ⬝ᵥ Q⁻¹ *ᵥ b) / 2) * Real.exp (-(x ⬝ᵥ Q *ᵥ x) / 2 + b ⬝ᵥ x)) := by
  rw [gaussianCanonical_eq_gaussianLaw, gaussianLaw_eq_withDensity _ hQ.inv]
  congr 1
  funext x
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr (ne_of_gt hQ.det_pos)
  have hdet : Q⁻¹.det ^ (-(1 : ℝ) / 2) = Real.sqrt Q.det := by
    -- Inverting the determinant reverses the sign of the exponent.
    rw [det_nonsing_inv, Ring.inverse_eq_inv, neg_div, Real.rpow_neg_eq_inv_rpow, inv_inv,
      Real.sqrt_eq_rpow]
  simp only [hdet, neg_dotProduct_sub_inv_mulVec_div_two_eq hQ.isHermitian.isSymm hunit b x,
    Real.exp_add, mul_assoc]

instance (b : ι → ℝ) (Q : Matrix ι ι ℝ) : IsGaussian (gaussianCanonical b Q) := by
  rw [gaussianCanonical_eq_gaussianLaw]
  infer_instance

/-- Each coordinate of `N_C(b, Q)` has as mean the matching coordinate of `Q⁻¹ b`. -/
@[simp]
theorem integral_eval_gaussianCanonical (b : ι → ℝ) (Q : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂gaussianCanonical b Q = (Q⁻¹ *ᵥ b) i := by
  rw [gaussianCanonical_eq_gaussianLaw, integral_eval_gaussianLaw]

/-- For positive-definite precision `Q`, the coordinates `x i` and `x j` of `N_C(b, Q)` have
covariance `Q⁻¹ i j`. -/
theorem covariance_eval_gaussianCanonical (b : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (i j : ι) : cov[fun x ↦ x i, fun x ↦ x j; gaussianCanonical b Q] = Q⁻¹ i j := by
  rw [gaussianCanonical_eq_gaussianLaw, covariance_eval_gaussianLaw _ hQ.inv.posSemidef]

/-- A Gaussian law with invertible precision `Q` is in canonical form with linear term `Q μ`. -/
theorem gaussianLaw_inv_eq_gaussianCanonical (μ : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : IsUnit Q.det) :
    gaussianLaw μ Q⁻¹ = gaussianCanonical (Q *ᵥ μ) Q := by
  rw [gaussianCanonical_eq_gaussianLaw, Matrix.nonsing_inv_mulVec_mulVec hQ]

end TauCeti.Probability
