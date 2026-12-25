/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.Pi

/-!
# Products of standard proper complex Gaussian laws

The centered identity-covariance proper complex Gaussian is the product of its scalar
coordinate laws. It can also be obtained by pairing independent standard real Gaussian
coordinates and scaling by `1 / √2`.
Consequently complex linear maps of independent standard coordinates have covariance `L * Lᴴ`.
This identifies independent-entry matrix models with the multivariate Gaussian model and supplies
their unitary invariance, including empty coordinate types and singular linear images. In
particular a linear combination `∑ i, a i * Z i` of independent standard coordinates is a standard
coordinate scaled by `√(∑ i, ‖a i‖ ^ 2)`, also when stated for independent random variables.

The product law has the density `π ^ (-N) exp (-∑ i, ‖w i‖ ^ 2)` with respect to Lebesgue measure,
where `N` is the number of coordinates, and a function `F` is integrable for it if and only if
`exp (-∑ i, ‖w i‖ ^ 2) • F w` is integrable for Lebesgue measure.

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
  congr 1
  funext z
  simp only [properComplexGaussianPDF_one_eq_prod, Pi.zero_apply, sub_zero, f]

omit [DecidableEq ι] in
/-- The law of independent standard proper complex Gaussian coordinates has density
`π ^ (-N) exp (-∑ i, ‖w i‖ ^ 2)` with respect to Lebesgue measure, where `N` is the number of
coordinates. -/
theorem pi_properComplexGaussianScalar_eq_withDensity :
    (Measure.pi fun _ : ι ↦ properComplexGaussianScalar) = volume.withDensity
      fun w ↦ ENNReal.ofReal (Real.exp (-∑ i, ‖w i‖ ^ 2) / Real.pi ^ Fintype.card ι) := by
  classical
  rw [← properComplexGaussianMeasure_zero_one_eq_pi,
    properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one]
  congr 1
  ext w
  simp [properComplexGaussianPDF_one]

omit [DecidableEq ι] in
/-- A function `F` is integrable for the law of independent standard proper complex Gaussian
coordinates if and only if `exp (-∑ i, ‖w i‖ ^ 2) • F w` is integrable for Lebesgue measure. -/
theorem integrable_pi_properComplexGaussianScalar_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : (ι → ℂ) → E} :
    Integrable F (Measure.pi fun _ : ι ↦ properComplexGaussianScalar) ↔
      Integrable fun w ↦ Real.exp (-∑ i, ‖w i‖ ^ 2) • F w := by
  rw [pi_properComplexGaussianScalar_eq_withDensity,
    MeasureTheory.integrable_withDensity_ofReal_iff (Continuous.aemeasurable (by fun_prop))
      (.of_forall fun w ↦ by positivity)]
  simp_rw [div_eq_inv_mul, mul_smul]
  exact integrable_smul_iff (by positivity) _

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

omit [DecidableEq ι] in
/-- A complex linear combination of independent standard proper complex Gaussian coordinates is a
standard proper complex Gaussian scaled by the Euclidean norm `√(∑ i, ‖a i‖ ^ 2)` of the
coefficients. -/
theorem map_sum_mul_pi_properComplexGaussianScalar (a : ι → ℂ) :
    (Measure.pi fun _ : ι ↦ properComplexGaussianScalar).map (fun z ↦ ∑ i, a i * z i) =
      properComplexGaussianScalar.map (fun z ↦ (√(∑ i, ‖a i‖ ^ 2) : ℂ) * z) := by
  classical
  set c : ℂ := ((√(∑ i, ‖a i‖ ^ 2) : ℝ) : ℂ)
  let L : Matrix Unit ι ℂ := Matrix.of fun _ i ↦ a i
  let M : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ c
  -- Both sides are the coordinate law of a proper complex Gaussian with covariance `L * Lᴴ`.
  have hLM : L * Lᴴ = M * Mᴴ := by
    ext
    have hc : c * star c = ∑ i, a i * star (a i) := by
      simp only [c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖a i‖), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simpa [L, M, Matrix.conjTranspose_apply] using hc.symm
  have hlhs : (fun z : ι → ℂ ↦ ∑ i, a i * z i) = (fun w : Unit → ℂ ↦ w ()) ∘ (L *ᵥ ·) := by
    funext z
    simp [L, Matrix.mulVec, dotProduct]
  have hrhs : (Measure.pi fun _ : Unit ↦ properComplexGaussianScalar).map
        ((fun w : Unit → ℂ ↦ w ()) ∘ (M *ᵥ ·)) =
      properComplexGaussianScalar.map (fun z ↦ c * z) := by
    have hM : (fun w : Unit → ℂ ↦ w ()) ∘ (M *ᵥ ·) = (fun z ↦ c * z) ∘ Function.eval () := by
      funext z
      simp [M, Matrix.mulVec, dotProduct]
    rw [hM, ← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_eval (fun _ : Unit ↦ properComplexGaussianScalar) ()).map_eq]
  rw [← hrhs, hlhs, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), map_mulVec_pi_properComplexGaussianScalar,
    map_mulVec_pi_properComplexGaussianScalar, hLM]

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

/-- **Linear combinations of independent proper complex Gaussians.** If the variables indexed by
`s` are independent standard proper complex Gaussians, then `∑ i ∈ s, a i * X i` has the law of
a standard proper complex Gaussian scaled by `√(∑ i ∈ s, ‖a i‖ ^ 2)`. -/
theorem hasLaw_sum_mul_properComplexGaussianScalar {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℂ} {s : Finset ι} (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) properComplexGaussianScalar P) (a : ι → ℂ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, a i * X i ω)
      (properComplexGaussianScalar.map fun z ↦ (√(∑ i ∈ s, ‖a i‖ ^ 2) : ℂ) * z) P := by
  convert hInd.hasLaw_sum_mul hLaw a using 1
  rw [map_sum_mul_pi_properComplexGaussianScalar (fun i : s ↦ a i),
    Finset.sum_coe_sort s fun i ↦ ‖a i‖ ^ 2]

end ProbabilityTheory.iIndepFun
