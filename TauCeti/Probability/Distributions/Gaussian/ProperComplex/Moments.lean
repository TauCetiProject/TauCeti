/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Covariance and pseudocovariance of proper complex Gaussians

For Hermitian positive semidefinite `C`, the complex covariance of
`properComplexGaussianMeasure m C` is `C`, and its complex pseudocovariance is zero.
Both statements use centered coordinate products and include
their integrability. Thus the factor one half and the signs of the off-diagonal blocks
in the real covariance agree with the proper complex convention, including singular laws.
The squared modulus of each centered coordinate is integrable and has mean its complex variance.
In particular, `integrable_norm_sq_properComplexGaussianScalar` and
`integral_norm_sq_properComplexGaussianScalar` give integrability and unit second moment for
the standard scalar law, `memLp_id_properComplexGaussianScalar` gives all its finite moments,
while `integral_id_properComplexGaussianScalar` and `integral_sq_properComplexGaussianScalar` say
that its mean and its pseudovariance `E w²` vanish.

The proofs use Mathlib's real Gaussian coordinate covariance and Fernique integrability.

## References

* D. Tse and P. Viswanath, *Fundamentals of Wireless Communication*, Cambridge University
  Press, 2005, appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every complex coordinate has all finite absolute moments, including at invalid
covariances where the law is a point mass. -/
theorem memLp_apply_properComplexGaussianMeasure (m : ι → ℂ) (C : Matrix ι ι ℂ)
    (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z ↦ z i) p (properComplexGaussianMeasure m C) :=
  (IsGaussian.memLp_id _ p hp).continuousLinearMap_comp
    (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ)

/-- Centered products defining the complex covariance are integrable at all parameters. -/
theorem integrable_mul_conj_sub_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun z ↦ (z i - m i) * star (z j - m j))
      (properComplexGaussianMeasure m C) := by
  have h k := (memLp_apply_properComplexGaussianMeasure m C k 2 (by simp)).sub
    (memLp_const (m k))
  exact (h i).integrable_mul (h j).star

/-- Centered products defining the complex pseudocovariance are integrable at all
parameters. -/
theorem integrable_mul_sub_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun z ↦ (z i - m i) * (z j - m j)) (properComplexGaussianMeasure m C) := by
  have h k := (memLp_apply_properComplexGaussianMeasure m C k 2 (by simp)).sub
    (memLp_const (m k))
  exact (h i).integrable_mul (h j)

private theorem integrable_real_centered_product (m : ι → ℂ) (C : Matrix ι ι ℂ)
    (a b : ι ⊕ ι) :
    Integrable (fun z ↦
      (complexToRealEuclidean ι z a - complexToRealEuclidean ι m a) *
      (complexToRealEuclidean ι z b - complexToRealEuclidean ι m b))
      (properComplexGaussianMeasure m C) := by
  have h k := (IsGaussian.memLp_dual (properComplexGaussianMeasure m C)
    ((EuclideanSpace.proj k).comp (complexToRealEuclidean ι).toContinuousLinearMap)
    2 (by simp)).sub (memLp_const (complexToRealEuclidean ι m k))
  exact (h a).integrable_mul (h b)

private theorem integral_real_centered_product (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (a b : ι ⊕ ι) :
    ∫ z, (complexToRealEuclidean ι z a - complexToRealEuclidean ι m a) *
        (complexToRealEuclidean ι z b - complexToRealEuclidean ι m b)
        ∂properComplexGaussianMeasure m C = complexGaussianRealCovariance C a b := by
  have h := covarianceBilinDual_eq_covariance
    (μ := multivariateGaussian (complexToRealEuclidean ι m) (complexGaussianRealCovariance C))
    IsGaussian.memLp_two_id (EuclideanSpace.proj a) (EuclideanSpace.proj b)
  rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id,
    integral_id_multivariateGaussian'] at h
  simp only [map_sub, EuclideanSpace.coe_proj] at h
  rw [covariance_eval_multivariateGaussian
    ((posSemidef_complexGaussianRealCovariance_iff C).2 hC)] at h
  rw [← map_complexToRealEuclidean_properComplexGaussianMeasure m C,
    integral_map (by fun_prop) (by fun_prop)] at h
  exact h

private theorem integrable_re_im_centered_products (m : ι → ℂ) (C : Matrix ι ι ℂ)
    (i j : ι) :
    Integrable (fun z ↦ ((z i).re - (m i).re) * ((z j).re - (m j).re))
        (properComplexGaussianMeasure m C) ∧
    Integrable (fun z ↦ ((z i).im - (m i).im) * ((z j).im - (m j).im))
        (properComplexGaussianMeasure m C) ∧
    Integrable (fun z ↦ ((z i).re - (m i).re) * ((z j).im - (m j).im))
        (properComplexGaussianMeasure m C) ∧
    Integrable (fun z ↦ ((z i).im - (m i).im) * ((z j).re - (m j).re))
        (properComplexGaussianMeasure m C) := by
  have h := integrable_real_centered_product m C
  simpa only [complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr] using
    And.intro (h (Sum.inl i) (Sum.inl j))
      (And.intro (h (Sum.inr i) (Sum.inr j))
        (And.intro (h (Sum.inl i) (Sum.inr j)) (h (Sum.inr i) (Sum.inl j))))

private theorem integral_re_im_centered_products (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (i j : ι) :
    (∫ z, ((z i).re - (m i).re) * ((z j).re - (m j).re)
        ∂properComplexGaussianMeasure m C) = (C i j).re / 2 ∧
    (∫ z, ((z i).im - (m i).im) * ((z j).im - (m j).im)
        ∂properComplexGaussianMeasure m C) = (C i j).re / 2 ∧
    (∫ z, ((z i).re - (m i).re) * ((z j).im - (m j).im)
        ∂properComplexGaussianMeasure m C) = -(C i j).im / 2 ∧
    (∫ z, ((z i).im - (m i).im) * ((z j).re - (m j).re)
        ∂properComplexGaussianMeasure m C) = (C i j).im / 2 := by
  have h := integral_real_centered_product m hC
  simpa only [complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr,
    complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inr_inr,
    complexGaussianRealCovariance_inl_inr, complexGaussianRealCovariance_inr_inl] using
    And.intro (h (Sum.inl i) (Sum.inl j))
      (And.intro (h (Sum.inr i) (Sum.inr j))
        (And.intro (h (Sum.inl i) (Sum.inr j)) (h (Sum.inr i) (Sum.inl j))))

/-- The complex covariance of a proper complex Gaussian is its covariance parameter. -/
theorem integral_mul_conj_sub_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    ∫ z, (z i - m i) * star (z j - m j) ∂properComplexGaussianMeasure m C = C i j := by
  have hint := integrable_mul_conj_sub_properComplexGaussianMeasure m C i j
  obtain ⟨hrr_int, hii_int, hri_int, hir_int⟩ := integrable_re_im_centered_products m C i j
  obtain ⟨hrr, hii, hri, hir⟩ := integral_re_im_centered_products m hC i j
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    rw [integral_add hrr_int hii_int, hrr, hii]
    ring
  · rw [← RCLike.im_eq_complex_im, ← integral_im hint, RCLike.im_eq_complex_im]
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, mul_neg]
    rw [integral_add]
    · rw [integral_neg, hri, hir]
      ring
    · simpa only [Pi.neg_def] using hri_int.neg
    · exact hir_int

/-- The complex pseudocovariance of a proper complex Gaussian vanishes. -/
theorem integral_mul_sub_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    ∫ z, (z i - m i) * (z j - m j) ∂properComplexGaussianMeasure m C = 0 := by
  have hint := integrable_mul_sub_properComplexGaussianMeasure m C i j
  obtain ⟨hrr_int, hii_int, hri_int, hir_int⟩ := integrable_re_im_centered_products m C i j
  obtain ⟨hrr, hii, hri, hir⟩ := integral_re_im_centered_products m hC i j
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.zero_re]
    rw [integral_sub hrr_int hii_int, hrr, hii]
    ring
  · rw [← RCLike.im_eq_complex_im, ← integral_im hint, RCLike.im_eq_complex_im]
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.zero_im]
    rw [integral_add hri_int hir_int, hri, hir]
    ring

/-- The squared modulus of a centered complex Gaussian coordinate is integrable, including
zero and invalid covariance parameters. -/
theorem integrable_norm_sq_sub_eval_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i : ι) :
    Integrable (fun z ↦ ‖z i - m i‖ ^ 2) (properComplexGaussianMeasure m C) := by
  simpa only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
    (integrable_mul_conj_sub_properComplexGaussianMeasure m C i i).re

/-- The mean squared modulus of a centered proper complex Gaussian coordinate is its
complex variance. In particular, it is one for a standard coordinate. -/
@[simp]
theorem integral_norm_sq_sub_eval_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) :
    ∫ z, ‖z i - m i‖ ^ 2 ∂properComplexGaussianMeasure m C = (C i i).re := by
  simpa only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
    (integral_re (integrable_mul_conj_sub_properComplexGaussianMeasure m C i i)).trans
      (congrArg RCLike.re (integral_mul_conj_sub_properComplexGaussianMeasure m hC i i))

/-- The squared modulus of a standard scalar proper complex Gaussian is integrable. -/
theorem integrable_norm_sq_properComplexGaussianScalar :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) properComplexGaussianScalar := by
  rw [properComplexGaussianScalar_def]
  have hcont : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := by fun_prop
  apply (integrable_map_measure (f := fun z : Unit → ℂ ↦ z ())
    (g := fun z : ℂ ↦ ‖z‖ ^ 2) hcont.aestronglyMeasurable
    (measurable_pi_apply ()).aemeasurable).2
  simpa [Function.comp_def] using integrable_norm_sq_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) 1 ()

/-- A standard scalar proper complex Gaussian has finite absolute moments of every finite
order. -/
theorem memLp_id_properComplexGaussianScalar (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp id p properComplexGaussianScalar := by
  rw [properComplexGaussianScalar_def, memLp_map_measure_iff aestronglyMeasurable_id
    (by fun_prop : Measurable fun z : Unit → ℂ ↦ z ()).aemeasurable]
  exact memLp_apply_properComplexGaussianMeasure _ _ () p hp

/-- The expected squared modulus of a standard scalar proper complex Gaussian is `1`. -/
theorem integral_norm_sq_properComplexGaussianScalar :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂properComplexGaussianScalar = 1 := by
  rw [properComplexGaussianScalar_def,
    integral_map (measurable_pi_apply ()).aemeasurable (by fun_prop)]
  simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) Matrix.PosSemidef.one ()

/-- A standard scalar proper complex Gaussian has mean zero. -/
@[simp]
theorem integral_id_properComplexGaussianScalar :
    ∫ z : ℂ, z ∂properComplexGaussianScalar = 0 := by
  rw [properComplexGaussianScalar_def,
    integral_map (measurable_pi_apply ()).aemeasurable (by fun_prop),
    ← eval_integral fun i ↦
      (memLp_apply_properComplexGaussianMeasure _ 1 i 1 (by simp)).integrable le_rfl,
    integral_id_properComplexGaussianMeasure]

/-- The pseudovariance `E w²` of a standard scalar proper complex Gaussian vanishes. -/
@[simp]
theorem integral_sq_properComplexGaussianScalar :
    ∫ z : ℂ, z ^ 2 ∂properComplexGaussianScalar = 0 := by
  rw [properComplexGaussianScalar_def,
    integral_map (measurable_pi_apply ()).aemeasurable (by fun_prop)]
  simpa only [sub_zero, ← sq] using integral_mul_sub_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) Matrix.PosSemidef.one () ()

end TauCeti.Probability
