/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Canonical parametrization of multivariate Gaussians

The law `gaussianCanonical b Q` uses inverse precision as covariance and has mean parameter
`Q⁻¹ *ᵥ b`. For positive-definite `Q`, `gaussianCanonical_eq_withDensity` rewrites
`multivariateGaussian_eq_withDensity` in these parameters and transports it to coordinate space.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian law on coordinate space with mean `Q⁻¹ *ᵥ b` and covariance parameter `Q⁻¹`.
When `Q⁻¹` is not positive semidefinite, this uses the fallback of `multivariateGaussian`. -/
noncomputable def gaussianCanonical (b : ι → ℝ) (Q : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 (Q⁻¹ *ᵥ b)) Q⁻¹).map WithLp.ofLp

/-- The coordinate law is the pushforward of the Euclidean multivariate Gaussian. -/
@[simp]
theorem gaussianCanonical_def (b : ι → ℝ) (Q : Matrix ι ι ℝ) :
    gaussianCanonical b Q =
      (multivariateGaussian (WithLp.toLp 2 (Q⁻¹ *ᵥ b)) Q⁻¹).map WithLp.ofLp := by
  rw [gaussianCanonical]

/-- Passing from coordinates to Euclidean space recovers the underlying
`multivariateGaussian`. -/
theorem gaussianCanonical_map_toLp (b : ι → ℝ) (Q : Matrix ι ι ℝ) :
    (gaussianCanonical b Q).map (WithLp.toLp 2) =
      multivariateGaussian (WithLp.toLp 2 (Q⁻¹ *ᵥ b)) Q⁻¹ := by
  rw [gaussianCanonical_def, ← MeasurableEquiv.coe_toLp 2 (ι → ℝ),
    ← MeasurableEquiv.coe_toLp_symm 2 (ι → ℝ), MeasurableEquiv.map_map_symm]

/-- For symmetric invertible precision `Q`, the centered exponent of the Gaussian
with mean `Q⁻¹ *ᵥ b` and covariance parameter `Q⁻¹` expands to the canonical exponent. -/
theorem _root_.Matrix.IsSymm.gaussianCanonical_exponent {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (hunit : IsUnit Q.det) (b x : ι → ℝ) :
    -⟪WithLp.toLp 2 x - WithLp.toLp 2 (Q⁻¹ *ᵥ b),
      (Q⁻¹)⁻¹.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 (Q⁻¹ *ᵥ b))⟫ / 2 =
      -(b ⬝ᵥ Q⁻¹ *ᵥ b) / 2 + (-(x ⬝ᵥ Q *ᵥ x) / 2 + b ⬝ᵥ x) := by
  have hmul : Q *ᵥ (Q⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv Q hunit, one_mulVec]
  have hquad : (x - Q⁻¹ *ᵥ b) ⬝ᵥ Q *ᵥ (x - Q⁻¹ *ᵥ b) =
      x ⬝ᵥ Q *ᵥ x + b ⬝ᵥ Q⁻¹ *ᵥ b - 2 * (b ⬝ᵥ x) := by
    rw [hQ.sub_dotProduct_mulVec_sub, hmul, dotProduct_comm (Q⁻¹ *ᵥ b) b,
      dotProduct_comm x b]
  rw [nonsing_inv_nonsing_inv (A := Q) hunit, ← WithLp.toLp_sub, real_inner_comm,
    inner_toEuclideanLin_toLp_eq_dotProduct_mulVec, hquad]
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
  simp only [hdet, hQ.isHermitian.isSymm.gaussianCanonical_exponent hunit b x,
    Real.exp_add, mul_assoc]

end TauCeti.Probability
