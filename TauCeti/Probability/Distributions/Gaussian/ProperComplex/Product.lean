/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Products of standard proper complex Gaussian laws

The centered identity-covariance proper complex Gaussian is the product of its scalar
coordinate laws. It can also be obtained by pairing independent standard real Gaussian
coordinates and scaling by `1 / √2`.
Consequently complex linear maps of independent standard coordinates have covariance `L * Lᴴ`.
This identifies independent-entry matrix models with the multivariate Gaussian model and supplies
their unitary invariance, including empty coordinate types and singular linear images.

## References

* D. Tse and P. Viswanath, *Fundamentals of Wireless Communication*, Cambridge University
  Press, 2005, appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix

namespace TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Independent standard proper complex Gaussian coordinates form the centered identity-covariance
proper complex Gaussian vector. -/
theorem properComplexGaussianMeasure_zero_one_eq_pi :
    properComplexGaussianMeasure (0 : ι → ℂ) 1 =
      Measure.pi (fun _ : ι ↦ properComplexGaussianScalar) := by
  let f := fun z : ℂ ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)
  have hf : Measurable f := by fun_prop
  let _ : SigmaFinite (volume.withDensity f) := by
    rw [← properComplexGaussianScalar_eq_withDensity]
    infer_instance
  rw [properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one,
    properComplexGaussianScalar_eq_withDensity, pi_withDensity (fun _ : ι ↦ volume)
      (fun _ ↦ hf), ← volume_pi]
  apply withDensity_congr_ae
  filter_upwards [] with z
  rw [properComplexGaussianPDF_one]
  simp only [Pi.zero_apply, sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i (_ : i ∈ Finset.univ) ↦
    (div_nonneg (Real.exp_pos (-‖z i‖ ^ 2)).le Real.pi_pos.le))]
  simp [Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]

/-- Pairing independent standard real Gaussian coordinates and scaling each pair by
`1 / √2` gives the centered proper complex Gaussian law with identity covariance. -/
theorem properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal :
    properComplexGaussianMeasure (0 : ι → ℂ) 1 =
      (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map
        (fun x i ↦ (Real.sqrt 2)⁻¹ • ((x (.inl i) : ℂ) + x (.inr i) * Complex.I)) := by
  let σ := (Real.sqrt 2)⁻¹
  have hcov : complexGaussianRealCovariance (1 : Matrix ι ι ℂ) =
      σ ^ 2 • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    simp only [complexGaussianRealCovariance_def, Matrix.realify_one, σ, inv_pow,
      Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hstd : multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 =
      (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    simpa using multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (ι ⊕ ι))
  have hreal :
      multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
          (complexGaussianRealCovariance (1 : Matrix ι ι ℂ)) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1).map (fun z ↦ σ • z) := by
    rw [hcov]
    simpa only [smul_zero, add_zero, zero_add] using
      (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
        Matrix.PosSemidef.one 0 σ).symm
  rw [properComplexGaussianMeasure_def, map_zero, hreal, hstd]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x i
  simp only [Function.comp_apply]
  rw [map_smul]
  simp only [Pi.smul_apply, complexToRealEuclidean_symm_apply, σ]

omit [DecidableEq ι] in
/-- A complex linear image of independent standard coordinates has covariance `L * Lᴴ`.
The target dimension may exceed the source dimension. -/
theorem map_mulVec_pi_properComplexGaussianScalar (L : Matrix κ ι ℂ) :
    (Measure.pi fun _ : ι ↦ properComplexGaussianScalar).map (fun z ↦ L *ᵥ z) =
      properComplexGaussianMeasure 0 (L * Lᴴ) := by
  classical
  rw [← properComplexGaussianMeasure_zero_one_eq_pi]
  simpa only [Matrix.mul_one, Matrix.mulVec_zero, add_zero] using
    map_affine_properComplexGaussianMeasure (0 : ι → ℂ) Matrix.PosSemidef.one L 0

omit [DecidableEq ι] in
/-- A complex matrix with orthonormal rows sends standard proper Gaussian coordinates to
independent standard proper Gaussian coordinates. -/
theorem map_mulVec_pi_properComplexGaussianScalar_of_mul_conjTranspose_eq_one
    (L : Matrix κ ι ℂ) (hL : L * Lᴴ = 1) :
    (Measure.pi fun _ : ι ↦ properComplexGaussianScalar).map (fun z ↦ L *ᵥ z) =
      Measure.pi (fun _ : κ ↦ properComplexGaussianScalar) := by
  classical
  rw [map_mulVec_pi_properComplexGaussianScalar, hL,
    properComplexGaussianMeasure_zero_one_eq_pi]

end TauCeti.Probability
