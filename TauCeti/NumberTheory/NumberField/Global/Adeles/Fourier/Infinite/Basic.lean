/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar

/-!
# Fourier analysis on the infinite adeles of a number field

Let `K` be a number field with `r₂` complex places, `K_∞` its infinite adeles, `ψ_∞` the standard
character of `K_∞` (`infiniteAdeleAddChar`), `x ↦ exp (-2πi ∑_w Tr_{K_w/ℝ} x_w)`, and `μ_∞` the
Haar measure that is Lebesgue measure at the real places and twice Lebesgue measure at the complex
places (`infiniteAdeleHaar`). This file shows that the Fourier transform
`𝓕_∞ f (y) = ∫ ψ_∞ (-x y) f (x) dμ_∞ (x)` (`infiniteAdeleFourier`) preserves the Schwartz
functions of the mixed space `ℝ^{r₁} × ℂ^{r₂}`, read on `K_∞` through
`InfiniteAdeleRing.continuousAddEquivMixedSpace`, and that `μ_∞` is self-dual:
`𝓕_∞ (𝓕_∞ f) (x) = f (-x)`.

Through the mixed space, `∑_w Tr_{K_w/ℝ} (x_w y_w)` is the Euclidean pairing
`mixedInner K x (T y)` for `T = TauCeti.NumberField.mixedEmbedding.traceToEuclidean K`, the
identity at real places and `z ↦ 2 conj z` at complex places (`infiniteAdeleTrace_mul`). So the
transform is `2 ^ r₂` times the Euclidean transform
`TauCeti.NumberField.mixedEmbedding.mixedFourier` composed with `-T`
(`mixedSchwartzFourier`), which is built from Mathlib's `SchwartzMap.fourierTransformCLM` on the
Euclidean model of the mixed space. The map `T` is self-adjoint with `|det T| = 4 ^ r₂`, so the
linear change of variables `ContinuousLinearEquiv.fourier_comp` and Mathlib's Fourier inversion
give `𝓕 (𝓕 φ) (x) = φ (-x)`, the factor `(2 ^ r₂) ^ 2` cancelling the Jacobian.

## Main definitions

* `TauCeti.GlobalNumberFields.infiniteAdeleFourier`: the Fourier transform on the infinite adeles.
* `TauCeti.GlobalNumberFields.mixedSchwartzFourier`: the corresponding continuous linear
  endomorphism of the Schwartz space of the mixed space.

## Main results

* `TauCeti.GlobalNumberFields.infiniteAdeleTrace_mul`: the trace of `x y` is
  `mixedInner K x (traceToEuclidean K y)`.
* `TauCeti.GlobalNumberFields.infiniteAdeleFourier_comp_continuousAddEquivMixedSpace`: the
  transform of a Schwartz function read on `K_∞` is `mixedSchwartzFourier`.
* `TauCeti.GlobalNumberFields.mixedSchwartzFourier_eq_integral`: `mixedSchwartzFourier` as an
  integral on the mixed space against the image of `μ_∞`.
* `TauCeti.GlobalNumberFields.mixedSchwartzFourier_mixedSchwartzFourier`: Fourier inversion,
  `𝓕 (𝓕 φ) (x) = φ (-x)`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §2.2.
-/

public section
noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding SchwartzMap
open TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate FourierTransform RealInnerProductSpace

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-- **The trace of a product of infinite adeles is the trace pairing on the mixed space**:
`∑_w Tr_{K_w/ℝ} (x_w y_w) = mixedInner K (e x) (traceToEuclidean K (e y))`, where
`e = InfiniteAdeleRing.continuousAddEquivMixedSpace K`. -/
theorem infiniteAdeleTrace_mul (x y : InfiniteAdeleRing K) :
    infiniteAdeleTrace K (x * y) = mixedInner K (eMixed x) (traceToEuclidean K (eMixed y)) := by
  rw [infiniteAdeleTrace_apply, sum_eq_sum_add_sum, mixedInner_def]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ ?_
  · rw [mult_isReal, Nat.cast_one, one_mul, InfiniteAdeleRing.mul_apply, map_mul,
      ← Completion.extensionEmbeddingOfIsReal_apply w.property,
      ← Completion.extensionEmbeddingOfIsReal_apply w.property]
    simp only [InfiniteAdeleRing.continuousAddEquivMixedSpace_apply,
      InfiniteAdeleRing.ringEquiv_mixedSpace_apply, traceToEuclidean_apply_isReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp only [mult_isComplex, Nat.cast_ofNat, InfiniteAdeleRing.mul_apply, map_mul,
      InfiniteAdeleRing.continuousAddEquivMixedSpace_apply,
      InfiniteAdeleRing.ringEquiv_mixedSpace_apply, traceToEuclidean_apply_isComplex, map_ofNat,
      Complex.conj_conj, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring

/-- The standard character of the infinite adeles at `-(x y)` is `𝐞` of the trace pairing. -/
theorem infiniteAdeleAddChar_neg_mul (x y : InfiniteAdeleRing K) :
    infiniteAdeleAddChar K (-(x * y)) =
      Real.fourierChar (mixedInner K (eMixed x) (traceToEuclidean K (eMixed y))) := by
  rw [infiniteAdeleAddChar_apply, map_neg (infiniteAdeleTrace K), neg_neg, infiniteAdeleTrace_mul]

/-! ### The Fourier transform on the infinite adeles -/

variable (K) in
/-- **The Fourier transform on the infinite adeles**, for the standard character `ψ_∞` and the
normalized Haar measure `μ_∞` (`infiniteAdeleHaar`): `𝓕_∞ f (y) = ∫ ψ_∞ (-x y) f (x) dμ_∞ (x)`.
It is `VectorFourier.fourierIntegral` for the multiplication pairing. -/
def infiniteAdeleFourier (f : InfiniteAdeleRing K → ℂ) : InfiniteAdeleRing K → ℂ :=
  VectorFourier.fourierIntegral (infiniteAdeleAddChar K) (infiniteAdeleHaar K)
    (LinearMap.mul (InfiniteAdeleRing K) (InfiniteAdeleRing K)) f

theorem infiniteAdeleFourier_apply (f : InfiniteAdeleRing K → ℂ) (y : InfiniteAdeleRing K) :
    infiniteAdeleFourier K f y =
      ∫ x, infiniteAdeleAddChar K (-(x * y)) • f x ∂infiniteAdeleHaar K :=
  (rfl)

/-- The infinite adelic transform is additive on integrable functions. -/
theorem infiniteAdeleFourier_add {f g : InfiniteAdeleRing K → ℂ}
    (hf : Integrable f (infiniteAdeleHaar K)) (hg : Integrable g (infiniteAdeleHaar K)) :
    infiniteAdeleFourier K (f + g) = infiniteAdeleFourier K f + infiniteAdeleFourier K g :=
  VectorFourier.fourierIntegral_add continuous_infiniteAdeleAddChar continuous_mul hf hg

/-- The infinite adelic transform is `ℂ`-homogeneous. -/
theorem infiniteAdeleFourier_smul (c : ℂ) (f : InfiniteAdeleRing K → ℂ) :
    infiniteAdeleFourier K (c • f) = c • infiniteAdeleFourier K f :=
  VectorFourier.fourierIntegral_const_smul _ _ _ _ c

/-- The infinite adelic transform of zero is zero. -/
@[simp]
theorem infiniteAdeleFourier_zero : infiniteAdeleFourier K 0 = 0 := by
  simpa using infiniteAdeleFourier_smul (K := K) 0 0

/-- The identification of the mixed space with the infinite adeles is a measurable embedding. -/
private theorem measurableEmbedding_continuousAddEquivMixedSpace_symm :
    MeasurableEmbedding (eMixed).symm :=
  (eMixed).symm.toHomeomorph.measurableEmbedding

open scoped Classical in
/-- A Schwartz function on the mixed space, read on the infinite adeles, is integrable for the
normalized Haar measure `μ_∞`. -/
theorem integrable_comp_continuousAddEquivMixedSpace (φ : 𝓢(mixedSpace K, ℂ)) :
    Integrable (fun x ↦ φ (eMixed x)) (infiniteAdeleHaar K) := by
  rw [infiniteAdeleHaar_def]
  refine Integrable.smul_measure ?_ (by simp)
  rw [measurableEmbedding_continuousAddEquivMixedSpace_symm.integrable_map_iff]
  simpa only [Function.comp_def, ContinuousAddEquiv.apply_symm_apply] using
    φ.integrable (μ := volume)

open scoped Classical in
/-- The automorphism `y ↦ -traceToEuclidean K y` of the mixed space, followed by the passage to the
Euclidean model. -/
private abbrev negTraceToEuclidean : mixedSpace K ≃L[ℝ] euclidean.mixedSpace K :=
  ((traceToEuclidean K).trans (ContinuousLinearEquiv.neg ℝ)).trans (euclidean.toMixed K).symm

open scoped Classical in
variable (K) in
/-- **The Fourier transform of Schwartz functions on the mixed space for the trace pairing**:
`mixedSchwartzFourier K φ (y) = 2 ^ r₂ • mixedFourier K φ (-traceToEuclidean K y)`
(`mixedSchwartzFourier_apply`). Read on the infinite adeles through
`InfiniteAdeleRing.continuousAddEquivMixedSpace`, it is the transform `infiniteAdeleFourier` for
`ψ_∞` and `μ_∞` (`infiniteAdeleFourier_comp_continuousAddEquivMixedSpace`). It is built from
Mathlib's `SchwartzMap.fourierTransformCLM` on the Euclidean model, so it preserves the Schwartz
space. -/
def mixedSchwartzFourier : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
  (2 ^ nrComplexPlaces K : ℂ) •
    (compCLMOfContinuousLinearEquiv ℂ (negTraceToEuclidean (K := K))).comp
      ((fourierTransformCLM ℂ).comp (compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed K)))

open scoped Classical in
theorem mixedSchwartzFourier_apply (φ : 𝓢(mixedSpace K, ℂ)) (y : mixedSpace K) :
    mixedSchwartzFourier K φ y =
      (2 ^ nrComplexPlaces K : ℂ) • mixedFourier K φ (-traceToEuclidean K y) := by
  have h := mixedFourier_toMixed K φ ((euclidean.toMixed K).symm (-traceToEuclidean K y))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h]
  simp [mixedSchwartzFourier, fourierTransformCLM_apply, fourier_coe,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_def]

open scoped Classical in
/-- **The infinite adelic transform of a Schwartz function is `mixedSchwartzFourier`**: for `φ`
Schwartz on the mixed space and `e = InfiniteAdeleRing.continuousAddEquivMixedSpace K`,
`𝓕_∞ (φ ∘ e) (y) = mixedSchwartzFourier K φ (e y)`. -/
theorem infiniteAdeleFourier_comp_continuousAddEquivMixedSpace (φ : 𝓢(mixedSpace K, ℂ))
    (y : InfiniteAdeleRing K) :
    infiniteAdeleFourier K (fun x ↦ φ (eMixed x)) y = mixedSchwartzFourier K φ (eMixed y) := by
  rw [infiniteAdeleFourier_apply, infiniteAdeleHaar_def, integral_smul_measure,
    measurableEmbedding_continuousAddEquivMixedSpace_symm.integral_map,
    mixedSchwartzFourier_apply, mixedFourier_apply]
  simp only [infiniteAdeleAddChar_neg_mul, ContinuousAddEquiv.apply_symm_apply,
    mixedInner_neg_right, neg_neg, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [← Complex.coe_smul]
  push_cast
  simp [smul_eq_mul]

open scoped Classical in
/-- **`mixedSchwartzFourier` as an integral on the mixed space**: it is the transform
`v ↦ ∫ 𝐞 (⟪u, T v⟫) φ u du` for `T = traceToEuclidean K` and the image `du` of `μ_∞` under
`InfiniteAdeleRing.continuousAddEquivMixedSpace`. -/
theorem mixedSchwartzFourier_eq_integral (φ : 𝓢(mixedSpace K, ℂ)) (v : mixedSpace K) :
    mixedSchwartzFourier K φ v =
      ∫ u, Real.fourierChar (mixedInner K u (traceToEuclidean K v)) • φ u
        ∂(infiniteAdeleHaar K).map eMixed := by
  have h := infiniteAdeleFourier_comp_continuousAddEquivMixedSpace φ ((eMixed).symm v)
  rw [ContinuousAddEquiv.apply_symm_apply, infiniteAdeleFourier_apply] at h
  have he : MeasurableEmbedding eMixed := (eMixed).toHomeomorph.measurableEmbedding
  rw [← h, he.integral_map]
  simp only [infiniteAdeleAddChar_neg_mul, ContinuousAddEquiv.apply_symm_apply]

open scoped Classical in
/-- The automorphism `-traceToEuclidean K` read on the Euclidean model. -/
private abbrev negTraceEuclidean : euclidean.mixedSpace K ≃L[ℝ] euclidean.mixedSpace K :=
  (euclidean.toMixed K).trans negTraceToEuclidean

open scoped Classical in
/-- `-traceToEuclidean K` is self-adjoint for the Euclidean inner product. -/
private theorem inner_negTraceEuclidean (u v : euclidean.mixedSpace K) :
    ⟪negTraceEuclidean u, v⟫ = ⟪u, negTraceEuclidean v⟫ := by
  have h (a b : mixedSpace K) :
      ⟪(euclidean.toMixed K).symm a, (euclidean.toMixed K).symm b⟫ = mixedInner K a b := by
    rw [← mixedInner_toMixed, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  conv_lhs => rw [← (euclidean.toMixed K).symm_apply_apply v]
  conv_rhs => rw [← (euclidean.toMixed K).symm_apply_apply u]
  simp only [negTraceEuclidean, negTraceToEuclidean, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.neg_apply, h]
  rw [mixedInner_comm, mixedInner_neg_right, mixedInner_neg_right,
    mixedInner_traceToEuclidean_comm]

open scoped Classical in
/-- The adjoint of the inverse of the self-adjoint `-traceToEuclidean K` is its inverse. -/
private theorem adjoint_negTraceEuclidean_symm :
    ContinuousLinearMap.adjoint ((negTraceEuclidean (K := K)).symm :
      euclidean.mixedSpace K →L[ℝ] euclidean.mixedSpace K) = (negTraceEuclidean (K := K)).symm := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simpa using (inner_negTraceEuclidean (negTraceEuclidean.symm x) (negTraceEuclidean.symm y)).symm

open scoped Classical in
/-- The absolute determinant of `-traceToEuclidean K` is `4 ^ r₂`. -/
private theorem abs_det_negTraceEuclidean :
    |(negTraceEuclidean (K := K)).toLinearEquiv.toLinearMap.det| = 4 ^ nrComplexPlaces K := by
  have hconj : (negTraceEuclidean (K := K)).toLinearEquiv.toLinearMap =
      ((euclidean.toMixed K).symm.toLinearEquiv : mixedSpace K →ₗ[ℝ] _) ∘ₗ
        ((-1 : ℝ) • (traceToEuclidean K : mixedSpace K →ₗ[ℝ] mixedSpace K)) ∘ₗ
          ((euclidean.toMixed K).symm.toLinearEquiv.symm : _ →ₗ[ℝ] mixedSpace K) := by
    ext x
    simp
  rw [hconj, LinearMap.det_conj,
    LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_det_traceToEuclidean]

open scoped Classical in
/-- **Fourier inversion for `mixedSchwartzFourier`**: `𝓕 (𝓕 φ) (x) = φ (-x)`. The measure
`μ_∞` is self-dual for `ψ_∞`: the factor `(2 ^ r₂) ^ 2` of the two transforms cancels the
Jacobian `4 ^ r₂` of `traceToEuclidean K`. -/
theorem mixedSchwartzFourier_mixedSchwartzFourier (φ : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    mixedSchwartzFourier K (mixedSchwartzFourier K φ) x = φ (-x) := by
  set τ := euclidean.toMixed K
  set A := negTraceEuclidean (K := K)
  set c : ℂ := 2 ^ nrComplexPlaces K
  set ψ : 𝓢(euclidean.mixedSpace K, ℂ) := compCLMOfContinuousLinearEquiv ℂ τ φ
  -- On the Euclidean model `mixedSchwartzFourier K φ` is `c • 𝓕 ψ ∘ A`.
  have hF (χ : 𝓢(mixedSpace K, ℂ)) (y : mixedSpace K) : mixedSchwartzFourier K χ y =
      c • 𝓕 (fun u ↦ χ (τ u)) (τ.symm (-traceToEuclidean K y)) := by
    rw [mixedSchwartzFourier_apply, ← mixedFourier_toMixed, ContinuousLinearEquiv.apply_symm_apply]
  have hcomp : (fun u ↦ mixedSchwartzFourier K φ (τ u)) = c • (𝓕 (ψ : _ → ℂ) ∘ A) := by
    ext u
    rw [hF]
    simp [ψ, A, τ, negTraceEuclidean, negTraceToEuclidean, compCLMOfContinuousLinearEquiv_apply,
      Function.comp_def]
  have hinv : 𝓕 (𝓕 (ψ : _ → ℂ)) (τ.symm x) = ψ (-τ.symm x) := by
    have h := congrFun (ψ.continuous.fourierInv_fourier_eq ψ.integrable (𝓕 ψ).integrable)
      (-τ.symm x)
    rwa [Real.fourierInv_eq_fourier_neg, neg_neg] at h
  have hsmul (g : euclidean.mixedSpace K → ℂ) (y : euclidean.mixedSpace K) :
      𝓕 (c • g) y = c • 𝓕 g y := by
    simp only [Real.fourier_eq, Pi.smul_apply, smul_comm _ c, integral_smul]
  have hy : τ.symm (-traceToEuclidean K x) = A (τ.symm x) := by
    simp [A, τ, negTraceEuclidean, negTraceToEuclidean]
  rw [hF, hcomp, hsmul, hy, A.fourier_comp, adjoint_negTraceEuclidean_symm,
    ContinuousLinearEquiv.coe_coe, A.symm_apply_apply, hinv, abs_det_negTraceEuclidean]
  have h4 : c * c * (((4 : ℝ) ^ nrComplexPlaces K)⁻¹ : ℝ) = 1 := by
    simp only [c, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_pow]
    norm_num
  rw [smul_smul, ← Complex.coe_smul, smul_smul, h4, one_smul]
  simp [ψ, τ]

end TauCeti.GlobalNumberFields
