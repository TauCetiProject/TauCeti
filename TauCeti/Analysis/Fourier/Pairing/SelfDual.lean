/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Fourier.Archimedean.SelfDual

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Transfer
import TauCeti.MeasureTheory.Integral.Bochner.Affine

/-!
# Self-dual measures for a nondegenerate pairing on a real or complex vector space

Let `V` be a finite-dimensional real vector space and `B` a nondegenerate real bilinear form on
`V`. For a Haar measure `dx` on `V`, the Fourier transform for the pairing `ψ_ℝ (B x y)`, with
`ψ_ℝ (t) = exp (2πi t)` (`𝐞`), is Mathlib's

`f̂ (y) = VectorFourier.fourierIntegral 𝐞 dx B f y = ∫ 𝐞 (-B x y) f x dx`.

This file constructs the **self-dual measure** `B.selfDualMeasure`, the unique Haar measure for
which the transform for `B.flip` inverts the transform for `B` up to `x ↦ -x`, and its analogue
`B.complexSelfDualMeasure` for a complex bilinear form and the character
`ψ_ℂ = 𝐞 ∘ Tr_{ℂ/ℝ}` (`TauCeti.complexTraceChar`). These are the archimedean cases of the self-dual
measures of Tate's thesis, for a general pairing in place of `(x, y) ↦ x y`.

## Construction

Fix the reference form `⟪e x, e y⟫` and the reference measure `e⁻¹_* dx` for the Euclidean
coordinates `e = toEuclidean`. For these, the transform is Mathlib's `𝓕` in coordinates and
inversion is `MeasureTheory.Integrable.fourierInv_fourier_eq`. Every `B` is
`(x, y) ↦ ⟪e (A x), e y⟫` for a unique linear `A` (Mathlib's
`LinearMap.BilinForm.symmCompOfNondegenerate`), invertible exactly when `B` is nondegenerate.
Precomposing the pairing with `A` multiplies the transform by `|det A|⁻¹`
(`VectorFourier.fourierIntegral_comp_linearEquiv`) and rescaling the measures by `c` multiplies
the double transform by `c ^ 2` (`VectorFourier.fourierIntegral_fourierIntegral_smul_measure`), so
`B.selfDualMeasure = |det A| ^ (1 / 2) • e⁻¹_* dx` satisfies Fourier inversion, and the
`c ^ 2` law gives uniqueness among Haar measures. Neither Pontryagin duality nor the identification
of the dual of `V` with `V` is used. The Euclidean coordinates are only an auxiliary choice:
`LinearMap.BilinForm.eq_selfDualMeasure` characterizes the self-dual measure without them.

With a single pairing the double transform is `f̂̂ (x) = f (-τ x)`, where `B (τ x) y = B y x`, since
the transform for `B` at `z` is the transform for `B.flip` at `τ z`; for symmetric `B` this is
`f (-x)` and for alternating `B` it is `f x`, for `f` integrable with integrable transform, at
points where `f` is continuous. Such a `τ` exists for every nondegenerate `B`
(`LinearMap.BilinForm.exists_transpose`).

## Main definitions

* `LinearMap.BilinForm.selfDualMeasure`: the self-dual measure of a real bilinear form.
* `LinearMap.BilinForm.fourierTransformCLM`: the transform for the self-dual measure, as a
  continuous linear map of the Schwartz space `𝓢(V, E)`.
* `LinearMap.BilinForm.complexSelfDualMeasure`: the self-dual measure of a complex bilinear form
  for `ψ_ℂ`, that of the real form `Tr_{ℂ/ℝ} ∘ B`.

## Main results

* `LinearMap.BilinForm.fourierIntegral_fourierIntegral_selfDualMeasure`: Fourier inversion for
  `B` and `B.flip`, for `f` integrable with integrable transform, at points of continuity.
* `LinearMap.BilinForm.fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose`:
  `f̂̂ (x) = f (-τ x)`, with the symmetric and alternating cases `..._of_isSymm`, `..._of_isAlt`.
* `LinearMap.BilinForm.selfDualMeasure_eq_zero_iff`: the self-dual measure vanishes exactly for
  degenerate forms.
* `LinearMap.BilinForm.integrable_selfDualMeasure`: Schwartz functions are integrable for every
  self-dual measure.
* `LinearMap.BilinForm.exists_fourierIntegral_selfDualMeasure_eq`: in suitable Euclidean
  coordinates the transform is a multiple of Mathlib's `𝓕`.
* `LinearMap.BilinForm.eq_selfDualMeasure`: a Haar measure satisfying inversion for one function
  `f` at one point `x` with `f (-x) ≠ 0` is the self-dual measure.
* `LinearMap.BilinForm.selfDualMeasure_compLeft`: replacing `B` by `(x, y) ↦ B (A x) y` multiplies
  the self-dual measure by `|det A| ^ (1 / 2)`; `selfDualMeasure_smul`: replacing `B` by `a • B`
  multiplies it by `|a| ^ (dim V / 2)`.
* `LinearMap.BilinForm.fourierTransformCLM_bijective`, `fourierTransformCLM_fourierTransformCLM`:
  the transform is a linear bijection of `𝓢(V, E)` with `f̂̂ (x) = f (-τ x)`.
* `LinearMap.BilinForm.selfDualMeasure_innerₗ`, `selfDualMeasure_mul`: Lebesgue measure is
  the self-dual measure of an inner product, in particular of the coordinate pairing on
  `EuclideanSpace ℝ ι`, and of `(x, y) ↦ x y` on `ℝ`.
* `LinearMap.BilinForm.fourierIntegral_fourierIntegral_complexSelfDualMeasure`,
  `fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_transpose` (with `..._of_isSymm`,
  `..._of_isAlt`) and `eq_complexSelfDualMeasure`: inversion and uniqueness over `ℂ`.
* `LinearMap.BilinForm.complexSelfDualMeasure_eq_selfDualMeasure`,
  `isAddHaarMeasure_complexSelfDualMeasure`: the complex self-dual measure is the self-dual measure
  of `Tr_{ℂ/ℝ} ∘ B`, an additive Haar measure for nondegenerate `B`.
* `LinearMap.BilinForm.integrable_complexSelfDualMeasure`: Schwartz functions are integrable for
  every complex self-dual measure.
* `LinearMap.BilinForm.complexSelfDualMeasure_compLeft`, `complexSelfDualMeasure_smul`: over `ℂ`
  the factors are `|det A|_ℂ ^ (1 / 2) = |det A|` and `|a|_ℂ ^ (dim V / 2) = |a| ^ dim V`, for the
  normalized absolute value `|z|_ℂ = |z| ^ 2`.
* `LinearMap.BilinForm.complexSelfDualMeasure_mul`: the complex self-dual measure of
  `(z, w) ↦ z w` is `2 dx dy`, as in `TauCeti.fourierIntegral_fourierIntegral_complexTraceChar`.

The transform of a dilation `x ↦ f (a • x)` is `VectorFourier.fourierIntegral_comp_smul`, whose
factor is `|a| ^ dim V` over `ℝ` and `|a|_ℂ ^ dim V` over `ℂ`
(`MeasureTheory.distribHaarChar_real_eq`, `MeasureTheory.distribHaarChar_complex_eq`).

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §2.2.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section Real

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### An auxiliary Euclidean structure

The Euclidean coordinates `toEuclidean` are an arbitrary choice, so the reference structure built
from them is private; `eq_selfDualMeasure` characterizes the self-dual measure without it. -/

variable (V) in
/-- The reference Euclidean form `(x, y) ↦ ⟪toEuclidean x, toEuclidean y⟫` on `V`. -/
private def referenceForm : BilinForm ℝ V :=
  (innerₗ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))).compl₁₂
    (toEuclidean : V ≃L[ℝ] _).toLinearEquiv.toLinearMap
    (toEuclidean : V ≃L[ℝ] _).toLinearEquiv.toLinearMap

variable (V) in
/-- The reference Haar measure on `V`: Lebesgue measure transported by `toEuclidean`. -/
private def referenceMeasure : Measure V :=
  Measure.map (toEuclidean : V ≃L[ℝ] _).symm volume

/-- The reference measure is the image of Lebesgue measure under `toEuclidean.symm`, viewed as a
measurable equivalence. -/
private theorem referenceMeasure_eq_map_measurableEquiv :
    referenceMeasure V =
      Measure.map (toEuclidean : V ≃L[ℝ] _).symm.toHomeomorph.toMeasurableEquiv volume := by
  rw [referenceMeasure, Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The reference form is the inner product in Euclidean coordinates. -/
private theorem referenceForm_apply (x y : V) :
    referenceForm V x y = ⟪toEuclidean x, toEuclidean y⟫ := by
  simp [referenceForm]

/-- The reference measure is an additive Haar measure. -/
private theorem isAddHaarMeasure_referenceMeasure : (referenceMeasure V).IsAddHaarMeasure :=
  (toEuclidean : V ≃L[ℝ] _).symm.isAddHaarMeasure_map volume

attribute [local instance] isAddHaarMeasure_referenceMeasure

omit [MeasurableSpace V] [BorelSpace V] in
/-- The reference form is symmetric. -/
private theorem referenceForm_flip : (referenceForm V).flip = referenceForm V := by
  ext x y
  simp [referenceForm_apply, real_inner_comm]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The reference form is nondegenerate. -/
private theorem referenceForm_nondegenerate : (referenceForm V).Nondegenerate :=
  ⟨fun x hx ↦ by simpa [referenceForm_apply] using hx x,
    fun y hy ↦ by simpa [referenceForm_apply] using hy y⟩

/-- The transform for the reference form and measure is Mathlib's `𝓕` in Euclidean
coordinates. -/
private theorem fourierIntegral_referenceForm (f : V → E) (w : V) :
    VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f w =
      𝓕 (f ∘ (toEuclidean : V ≃L[ℝ] _).symm) (toEuclidean w) := by
  rw [VectorFourier.fourierIntegral, referenceMeasure_eq_map_measurableEquiv, integral_map_equiv,
    fourier_eq]
  simp [referenceForm_apply]

omit [NormedSpace ℂ E] in
/-- Integrability for the reference measure is integrability in Euclidean coordinates. -/
private theorem integrable_referenceMeasure_iff {f : V → E} :
    Integrable f (referenceMeasure V) ↔ Integrable (f ∘ (toEuclidean : V ≃L[ℝ] _).symm) := by
  rw [referenceMeasure_eq_map_measurableEquiv, integrable_map_equiv,
    Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]

/-- **Fourier inversion for the reference form and measure.** -/
private theorem fourierIntegral_fourierIntegral_referenceForm [CompleteSpace E] {f : V → E}
    (hf : Integrable f (referenceMeasure V))
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f)
      (referenceMeasure V))
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V).flip
      (VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f) x = f (-x) := by
  set e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean with he
  set g : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) → E := f ∘ e.symm
  have hF : VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f =
      𝓕 g ∘ e := funext (fourierIntegral_referenceForm f)
  have hg : Integrable g := integrable_referenceMeasure_iff.1 hf
  have hg' : Integrable (𝓕 g) := by
    have := integrable_referenceMeasure_iff.1 (hF ▸ hf')
    simpa [Function.comp_def, e] using this
  have hgx : ContinuousAt g (-(e x)) := by
    refine ContinuousAt.comp ?_ e.symm.continuous.continuousAt
    simpa [map_neg] using hx
  -- In coordinates, the double transform is `𝓕 (𝓕 g)`.
  have hFF : VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V).flip
      (𝓕 g ∘ e) x = 𝓕 (𝓕 g) (e x) := by
    rw [referenceForm_flip, fourierIntegral_referenceForm, ← he, Function.comp_assoc,
      ContinuousLinearEquiv.self_comp_symm, Function.comp_id]
  -- Fourier inversion in coordinates.
  have hinv : 𝓕 (𝓕 g) (e x) = g (-(e x)) := by
    rw [← hg.fourierInv_fourier_eq hg' hgx, fourierInv_eq_fourier_neg, neg_neg]
  rw [hF, hFF, hinv]
  simp [g]

/-! ### The Gram operator and the self-dual measure -/

/-- The Gram operator of `B` relative to the reference form: the linear map `A` with
`B x y = referenceForm V (A x) y`. It is invertible exactly when `B` is nondegenerate. -/
private def gramOperator (B : BilinForm ℝ V) : V →ₗ[ℝ] V :=
  B.symmCompOfNondegenerate (referenceForm V) referenceForm_nondegenerate

omit [MeasurableSpace V] [BorelSpace V] in
/-- `B` is the reference form precomposed in the first variable with its Gram operator. -/
private theorem compLeft_gramOperator (B : BilinForm ℝ V) :
    (referenceForm V).compLeft B.gramOperator = B := by
  ext x y
  simp [compLeft_apply, gramOperator]

/-- The Gram operator of a nondegenerate form, as a linear automorphism: `B.toDual hB` followed by
the inverse of the reference form's `toDual`. -/
private def gramEquiv {B : BilinForm ℝ V} (hB : B.Nondegenerate) : V ≃ₗ[ℝ] V :=
  B.toDual hB ≪≫ₗ ((referenceForm V).toDual referenceForm_nondegenerate).symm

omit [MeasurableSpace V] [BorelSpace V] in
/-- The underlying linear map of `gramEquiv hB` is the Gram operator. -/
private theorem coe_gramEquiv {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    (gramEquiv hB : V →ₗ[ℝ] V) = B.gramOperator := by
  ext x
  refine sub_eq_zero.1 (referenceForm_nondegenerate.1 _ fun y ↦ ?_)
  simp [gramEquiv, gramOperator, toDual_def]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Gram operator of a nondegenerate form has nonzero determinant. -/
private theorem det_gramOperator_ne_zero {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    LinearMap.det B.gramOperator ≠ 0 := by
  rw [← coe_gramEquiv hB]
  exact (LinearEquiv.isUnit_det' _).ne_zero

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The scale factor `|det A| ^ (1 / 2)` of an invertible `A` is nonzero. -/
private theorem sqrt_nnnorm_det_ne_zero {A : V →ₗ[ℝ] V} (hA : LinearMap.det A ≠ 0) :
    NNReal.sqrt ‖LinearMap.det A‖₊ ≠ 0 := by
  simpa using hA

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The square of the scale factor `|det A| ^ (1 / 2)` is `|det A|`. -/
private theorem coe_sqrt_nnnorm_det_sq (A : V →ₗ[ℝ] V) :
    (NNReal.sqrt ‖LinearMap.det A‖₊ : ℝ) ^ 2 = |LinearMap.det A| := by
  simp [Real.sq_sqrt (abs_nonneg _)]

/-- **The self-dual measure** of a bilinear form `B` on a finite-dimensional real vector space
`V`: `|det A| ^ (1 / 2)` times Lebesgue measure in auxiliary Euclidean coordinates, where `A` is
the matrix of `B` in those coordinates. For `B` nondegenerate it is the unique Haar measure for
which the transform `f̂ (y) = ∫ 𝐞 (-B x y) f x dx` and the transform for `B.flip` are inverse up
to `x ↦ -x` (`fourierIntegral_fourierIntegral_selfDualMeasure`, `eq_selfDualMeasure`). -/
def selfDualMeasure (B : BilinForm ℝ V) : Measure V :=
  ((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V

/-- The self-dual measure of a nondegenerate form is an additive Haar measure. -/
theorem isAddHaarMeasure_selfDualMeasure {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    B.selfDualMeasure.IsAddHaarMeasure := by
  rw [selfDualMeasure]
  exact Measure.IsAddHaarMeasure.smul _
    (by simpa using sqrt_nnnorm_det_ne_zero (det_gramOperator_ne_zero hB)) ENNReal.coe_ne_top

/-- The self-dual measure is σ-finite; for a degenerate form it is zero
(`selfDualMeasure_eq_zero_iff`). -/
instance sigmaFinite_selfDualMeasure (B : BilinForm ℝ V) : SigmaFinite B.selfDualMeasure := by
  rw [selfDualMeasure, ← ENNReal.smul_def]
  infer_instance

/-- **The self-dual measure vanishes exactly for degenerate forms.** -/
theorem selfDualMeasure_eq_zero_iff {B : BilinForm ℝ V} :
    B.selfDualMeasure = 0 ↔ ¬B.Nondegenerate := by
  refine ⟨fun h hB ↦ ?_, fun hB ↦ ?_⟩
  · have := isAddHaarMeasure_selfDualMeasure hB
    exact NeZero.ne B.selfDualMeasure h
  have hdet : LinearMap.det B.gramOperator = 0 := by
    by_contra hdet
    obtain ⟨hinj, hsurj⟩ :=
      (Module.End.isUnit_iff _).1 (LinearMap.isUnit_iff_isUnit_det _ |>.2 (Ne.isUnit hdet))
    have hBA (x y : V) : B x y = referenceForm V (B.gramOperator x) y := by
      conv_lhs => rw [← compLeft_gramOperator B]
      rw [compLeft_apply]
    refine hB ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · refine (injective_iff_map_eq_zero _).1 hinj x (referenceForm_nondegenerate.1 _ fun y ↦ ?_)
      rw [← hBA]
      exact hx y
    · refine referenceForm_nondegenerate.2 y fun z ↦ ?_
      obtain ⟨x, rfl⟩ := hsurj z
      rw [← hBA]
      exact hy x
  rw [selfDualMeasure, hdet]
  simp

/-- **Schwartz functions are integrable for every self-dual measure**; for a degenerate form the
self-dual measure is zero (`selfDualMeasure_eq_zero_iff`). -/
theorem integrable_selfDualMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : BilinForm ℝ V) (g : 𝓢(V, G)) : Integrable g B.selfDualMeasure := by
  by_cases hB : B.Nondegenerate
  · have := isAddHaarMeasure_selfDualMeasure hB
    exact g.integrable
  rw [selfDualMeasure_eq_zero_iff.2 hB]
  exact integrable_zero_measure

/-- The transform for `(x, y) ↦ referenceForm V (A x) y` and `|det A| ^ (1 / 2)` times the
reference measure is `|det A| ^ (-1 / 2)` times the reference transform of `f ∘ A⁻¹`. -/
private theorem fourierIntegral_smul_referenceMeasure_comp (A : V ≃ₗ[ℝ] V) (f : V → E) :
    VectorFourier.fourierIntegral 𝐞
        (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V)
        (referenceForm V ∘ₗ (A : V →ₗ[ℝ] V)) f =
      (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ)⁻¹ : ℝ) : ℂ) •
        VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) (f ∘ A.symm) := by
  have hs : (NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ) ≠ 0 := by
    exact_mod_cast sqrt_nnnorm_det_ne_zero (LinearEquiv.isUnit_det' A).ne_zero
  rw [VectorFourier.fourierIntegral_smul_measure, VectorFourier.fourierIntegral_comp_linearEquiv,
    ← Complex.coe_smul, smul_smul, ← coe_sqrt_nnnorm_det_sq]
  congr 1
  push_cast
  field_simp [hs]

/-- Fourier inversion for `(x, y) ↦ referenceForm V (A x) y` and `|det A| ^ (1 / 2)` times the
reference measure. -/
private theorem fourierIntegral_fourierIntegral_compLeft [CompleteSpace E] (A : V ≃ₗ[ℝ] V)
    {f : V → E}
    (hf : Integrable f
      (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V))
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞
      (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V)
      ((referenceForm V).compLeft (A : V →ₗ[ℝ] V)) f)
      (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V))
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral 𝐞
        (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V)
        ((referenceForm V).compLeft (A : V →ₗ[ℝ] V)).flip
        (VectorFourier.fourierIntegral 𝐞
          (((NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V)
          ((referenceForm V).compLeft (A : V →ₗ[ℝ] V)) f) x = f (-x) := by
  rw [compLeft_eq_comp] at hf' ⊢
  rw [fourierIntegral_smul_referenceMeasure_comp] at hf' ⊢
  set s : ℝ≥0 := NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊
  set G := VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) (f ∘ A.symm)
    with hGdef
  have hs : s ≠ 0 := sqrt_nnnorm_det_ne_zero (LinearEquiv.isUnit_det' A).ne_zero
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hg : Integrable (f ∘ A.symm) (referenceMeasure V) :=
    ((integrable_smul_measure (by simpa using hs) ENNReal.coe_ne_top).1 hf).comp_linearEquiv _
  have hG : Integrable G (referenceMeasure V) :=
    (integrable_smul_iff (by simpa using hs') G).1
      ((integrable_smul_measure (by simpa using hs) ENNReal.coe_ne_top).1 hf')
  have hgx : ContinuousAt (f ∘ A.symm) (-(A x)) := by
    refine ContinuousAt.comp ?_ (LinearMap.continuous_of_finiteDimensional _).continuousAt
    simpa using hx
  -- The outer transform for the precomposed pairing is the reference one at `A x`.
  have hflip : VectorFourier.fourierIntegral 𝐞 (referenceMeasure V)
      (BilinForm.flip (referenceForm V ∘ₗ (A : V →ₗ[ℝ] V))) G x =
      VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V).flip G (A x) := by
    rw [flip_eq_linearMap_flip, VectorFourier.fourierIntegral_flip_comp,
      ← flip_eq_linearMap_flip, LinearEquiv.coe_toLinearMap]
  have h1 : (s : ℂ) * (((s : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs', Complex.ofReal_one]
  rw [VectorFourier.fourierIntegral_smul_measure, VectorFourier.fourierIntegral_const_smul,
    Pi.smul_apply, Pi.smul_apply, smul_smul, h1, one_smul, hflip, hGdef,
    fourierIntegral_fourierIntegral_referenceForm hg hG hgx]
  simp

/-- **Fourier inversion for the self-dual measure.** For a nondegenerate bilinear form `B` on a
finite-dimensional real vector space and `f` integrable with integrable transform
`f̂ (y) = ∫ 𝐞 (-B x y) f x dx` for `dx = B.selfDualMeasure`, the transform of `f̂` for `B.flip`
at `x` is `f (-x)`, whenever `f` is continuous at `-x`. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure [CompleteSpace E] {B : BilinForm ℝ V}
    (hB : B.Nondegenerate) {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B.flip
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f (-x) := by
  have h := fourierIntegral_fourierIntegral_compLeft (gramEquiv hB) (f := f) (x := x)
  simp only [coe_gramEquiv, compLeft_gramOperator] at h
  exact h hf hf' hx

/-! ### Uniqueness -/

/-- **Uniqueness of the self-dual measure.** If, for an additive Haar measure `μ`, the transform
for `B.flip` inverts the transform for `B` at a single point `x` of a single integrable `f` with
integrable transform, continuous at `-x` and with `f (-x) ≠ 0`, then `μ` is the self-dual
measure. -/
theorem eq_selfDualMeasure [CompleteSpace E] {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → E} (hf : Integrable f μ)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 μ B f) μ) {x : V}
    (hx : ContinuousAt f (-x)) (hfx : f (-x) ≠ 0)
    (h : VectorFourier.fourierIntegral 𝐞 μ B.flip (VectorFourier.fourierIntegral 𝐞 μ B f) x =
      f (-x)) :
    μ = B.selfDualMeasure := by
  have := isAddHaarMeasure_selfDualMeasure hB
  set c : ℝ≥0 := Measure.addHaarScalarFactor μ B.selfDualMeasure
  have hμ : μ = (c : ℝ≥0∞) • B.selfDualMeasure := by
    rw [← ENNReal.smul_def]
    exact Measure.isAddLeftInvariant_eq_smul μ B.selfDualMeasure
  have hc : c ≠ 0 := by
    rintro hc0
    rw [hc0, ENNReal.coe_zero, zero_smul] at hμ
    exact (NeZero.ne μ) hμ
  rw [hμ] at hf hf' h
  rw [VectorFourier.fourierIntegral_fourierIntegral_smul_measure, Pi.smul_apply,
    fourierIntegral_fourierIntegral_selfDualMeasure hB
      ((integrable_smul_measure (by simpa using hc) ENNReal.coe_ne_top).1 hf)
      ((VectorFourier.integrable_fourierIntegral_smul_measure_iff _ _ _ _ hc f).1 hf') hx] at h
  have hc2 : ((c : ℝ) : ℂ) ^ 2 = 1 :=
    smul_left_injective ℂ hfx (h.trans (one_smul ℂ _).symm)
  have hc1 : (c : ℝ) = 1 := by
    have : (c : ℝ) ^ 2 = 1 := by exact_mod_cast hc2
    exact (pow_eq_one_iff_of_nonneg c.coe_nonneg two_ne_zero).1 this
  rw [hμ, show c = 1 from NNReal.coe_eq_one.1 hc1, ENNReal.coe_one, one_smul]

/-! ### A single pairing -/

/-- **Fourier inversion with a single pairing**: `f̂̂ (x) = f (-τ x)` for the self-dual measure,
where `B (τ x) y = B y x`, for `f` integrable with integrable transform and continuous at
`-τ x`. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose [CompleteSpace E]
    {B : BilinForm ℝ V} (hB : B.Nondegenerate) {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x)
    {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f (-τ x)) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f (-τ x) := by
  rw [VectorFourier.fourierIntegral_eq_fourierIntegral_flip _ _ hτ, ← flip_eq_linearMap_flip]
  exact fourierIntegral_fourierIntegral_selfDualMeasure hB hf hf' hx

/-- For a symmetric nondegenerate `B`, `f̂̂ (x) = f (-x)` for `f` integrable with integrable
transform, at points `x` where `f` is continuous at `-x`. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure_of_isSymm [CompleteSpace E]
    {B : BilinForm ℝ V} (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f (-x) :=
  fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB (τ := fun x : V ↦ x)
    hsymm.eq hf hf' hx

/-- For an alternating nondegenerate `B`, `f̂̂ (x) = f x` for `f` integrable with integrable
transform, at points where `f` is continuous. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure_of_isAlt [CompleteSpace E]
    {B : BilinForm ℝ V} (hB : B.Nondegenerate) (halt : B.IsAlt)
    {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f x) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f x := by
  have h := fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB (τ := fun x : V ↦ -x)
    (fun x y ↦ by rw [LinearMap.map_neg₂, halt.neg_eq]) hf hf' (x := x) (by simpa using hx)
  simpa using h

/-! ### Changing the pairing -/

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Gram operator of `(x, y) ↦ B (A x) y` is that of `B` composed with `A`. -/
private theorem gramOperator_compLeft (B : BilinForm ℝ V) (A : V →ₗ[ℝ] V) :
    (B.compLeft A).gramOperator = B.gramOperator ∘ₗ A := by
  ext x
  refine sub_eq_zero.1 (referenceForm_nondegenerate.1 _ fun y ↦ ?_)
  simp [gramOperator, compLeft_apply]

omit [BorelSpace V] in
/-- **Changing the pairing by `A`**: the self-dual measure of `(x, y) ↦ B (A x) y` is
`|det A| ^ (1 / 2)` times that of `B`. -/
theorem selfDualMeasure_compLeft (B : BilinForm ℝ V) (A : V →ₗ[ℝ] V) :
    (B.compLeft A).selfDualMeasure =
      ((NNReal.sqrt ‖LinearMap.det A‖₊ : ℝ≥0) : ℝ≥0∞) • B.selfDualMeasure := by
  rw [selfDualMeasure, selfDualMeasure, gramOperator_compLeft, LinearMap.det_comp, nnNorm_mul,
    NNReal.sqrt_mul, smul_smul, ENNReal.coe_mul, mul_comm]

omit [BorelSpace V] in
/-- **Rescaling the pairing by `a`** rescales the self-dual measure by `|a| ^ (dim V / 2)`. -/
theorem selfDualMeasure_smul (B : BilinForm ℝ V) (a : ℝ) :
    (a • B).selfDualMeasure =
      ((NNReal.sqrt (‖a‖₊ ^ Module.finrank ℝ V) : ℝ≥0) : ℝ≥0∞) • B.selfDualMeasure := by
  have h : a • B = B.compLeft (a • LinearMap.id) := by
    ext x y
    simp [compLeft_apply]
  rw [h, selfDualMeasure_compLeft, LinearMap.det_smul, LinearMap.det_id, mul_one, nnNorm_pow]

/-! ### Schwartz functions -/

/-- The transform for the self-dual measure in Euclidean coordinates: with `A` the Gram operator,
`f̂ (w) = |det A| ^ (-1 / 2) 𝓕 (f ∘ A⁻¹ ∘ toEuclidean⁻¹) (toEuclidean w)`. -/
private theorem fourierIntegral_selfDualMeasure_eq {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    (f : V → E) (w : V) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f w =
      (((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ)⁻¹ : ℝ) : ℂ) •
        𝓕 (f ∘ (gramEquiv hB).symm ∘ (toEuclidean : V ≃L[ℝ] _).symm) (toEuclidean w) := by
  have hB' : referenceForm V ∘ₗ (gramEquiv hB : V →ₗ[ℝ] V) = B := by
    rw [← compLeft_eq_comp, coe_gramEquiv, compLeft_gramOperator]
  calc VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f w
      = VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure
          (referenceForm V ∘ₗ (gramEquiv hB : V →ₗ[ℝ] V)) f w := by rw [hB']
    _ = _ := by
      rw [selfDualMeasure, ← coe_gramEquiv hB, fourierIntegral_smul_referenceMeasure_comp,
        Pi.smul_apply, fourierIntegral_referenceForm]
      rfl

/-- **The transform for the self-dual measure in Euclidean coordinates**: there are a constant `c`
and continuous linear equivalences `L`, `M` of `V` with Euclidean space such that
`f̂ (w) = c • 𝓕 (f ∘ L⁻¹) (M w)` for every `f : V → E`. For degenerate `B` the self-dual measure
is zero and `c = 0`. -/
theorem exists_fourierIntegral_selfDualMeasure_eq (B : BilinForm ℝ V) :
    ∃ (c : ℂ) (L M : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
      ∀ (f : V → E) (w : V),
        VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f w = c • 𝓕 (f ∘ L.symm) (M w) := by
  by_cases hB : B.Nondegenerate
  · refine ⟨(((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ)⁻¹ : ℝ) : ℂ),
      (gramEquiv hB).toContinuousLinearEquiv.trans toEuclidean, toEuclidean, fun f w ↦ ?_⟩
    rw [fourierIntegral_selfDualMeasure_eq hB]
    simp only [Function.comp_def, ContinuousLinearEquiv.symm_trans_apply,
      LinearEquiv.coe_toContinuousLinearEquiv_symm']
  refine ⟨0, toEuclidean, toEuclidean, fun f w ↦ ?_⟩
  rw [selfDualMeasure_eq_zero_iff.2 hB, zero_smul]
  simp [VectorFourier.fourierIntegral]

/-- **The transform for the self-dual measure on Schwartz space**, for a nondegenerate `B`:
`f ↦ (y ↦ ∫ 𝐞 (-B x y) f x dx)`, as a continuous linear map of `𝓢(V, E)`
(`coe_fourierTransformCLM`). -/
def fourierTransformCLM {B : BilinForm ℝ V} (hB : B.Nondegenerate) : 𝓢(V, E) →L[ℂ] 𝓢(V, E) :=
  (((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ)⁻¹ : ℝ) : ℂ) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEuclidean : V ≃L[ℝ] _)) ∘L
      (SchwartzMap.fourierTransformCLM ℂ) ∘L
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        ((toEuclidean : V ≃L[ℝ] _).symm.trans (gramEquiv hB).toContinuousLinearEquiv.symm)))

/-- `fourierTransformCLM hB f` is the transform of `f` for `B` and the self-dual measure. -/
@[simp]
theorem coe_fourierTransformCLM {B : BilinForm ℝ V} (hB : B.Nondegenerate) (f : 𝓢(V, E)) :
    ⇑(fourierTransformCLM hB f) = VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f := by
  funext w
  rw [fourierIntegral_selfDualMeasure_eq hB]
  simp [fourierTransformCLM, SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
    Function.comp_def]

/-- **Fourier inversion on Schwartz space**: `f̂̂ (x) = f (-τ x)` for `B (τ x) y = B y x`. -/
theorem fourierTransformCLM_fourierTransformCLM [CompleteSpace E] {B : BilinForm ℝ V}
    (hB : B.Nondegenerate) {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x) (f : 𝓢(V, E)) (x : V) :
    fourierTransformCLM hB (fourierTransformCLM hB f) x = f (-τ x) := by
  have := isAddHaarMeasure_selfDualMeasure hB
  rw [coe_fourierTransformCLM, coe_fourierTransformCLM]
  refine fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB hτ f.integrable ?_
    f.continuous.continuousAt
  rw [← coe_fourierTransformCLM hB]
  exact SchwartzMap.integrable _

/-- **The transform for the self-dual measure is a linear bijection of Schwartz space.** -/
theorem fourierTransformCLM_bijective [CompleteSpace E] {B : BilinForm ℝ V}
    (hB : B.Nondegenerate) : Function.Bijective (fourierTransformCLM (E := E) hB) := by
  obtain ⟨τ, hτ⟩ := exists_transpose hB
  refine SchwartzMap.bijective_of_apply_apply (τ.trans (LinearEquiv.neg ℝ)).toContinuousLinearEquiv
    fun f ↦ ?_
  ext x
  rw [fourierTransformCLM_fourierTransformCLM hB hτ]
  simp

/-! ### Examples -/

/-- **Lebesgue measure is the self-dual measure of the inner product** on a finite-dimensional
real inner product space; for `EuclideanSpace ℝ ι` this is the product measure of the coordinate
pairing `∑ xᵢ yᵢ`. -/
theorem selfDualMeasure_innerₗ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] :
    selfDualMeasure (innerₗ F) = volume := by
  have hB : (innerₗ F).Nondegenerate :=
    ⟨fun x hx ↦ by simpa using hx x, fun y hy ↦ by simpa using hy y⟩
  have hflip : LinearMap.BilinForm.flip (innerₗ F) = innerₗ F := by
    ext x y
    simp [real_inner_comm]
  set g : 𝓢(F, ℂ) := SchwartzMap.gaussian (b := π) (by simpa using Real.pi_pos)
  have hF : VectorFourier.fourierIntegral 𝐞 volume (innerₗ F) g = g := by
    ext w
    simp_rw [VectorFourier.fourierIntegral, innerₗ_apply_apply]
    rw [← fourier_eq, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_gaussian_pi]
  refine (eq_selfDualMeasure hB volume g.integrable (by rw [hF]; exact g.integrable) (x := 0)
    g.continuous.continuousAt (by simp [g]) ?_).symm
  rw [hflip, hF, hF, neg_zero]

/-- **Lebesgue measure on `ℝ` is the self-dual measure of `(x, y) ↦ x y`.** -/
theorem selfDualMeasure_mul : selfDualMeasure (LinearMap.mul ℝ ℝ) = volume := by
  have h : LinearMap.mul ℝ ℝ = innerₗ ℝ :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [mul_comm]
  rw [h, selfDualMeasure_innerₗ]

end Real

/-! ### The complex case -/

section Complex

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The self-dual measure of a complex bilinear form** `B` for the character
`ψ_ℂ = 𝐞 ∘ Tr_{ℂ/ℝ}`: the self-dual measure of the real form `Tr_{ℂ/ℝ} ∘ B`
(`LinearMap.compBilinForm`), since `ψ_ℂ (B x y) = 𝐞 (Tr_{ℂ/ℝ} (B x y))`. -/
def complexSelfDualMeasure (B : BilinForm ℂ V) : Measure V :=
  ((Algebra.trace ℝ ℂ).compBilinForm B).selfDualMeasure

omit [BorelSpace V] in
/-- The complex self-dual measure of `B` is the self-dual measure of the real form
`Tr_{ℂ/ℝ} ∘ B`. -/
theorem complexSelfDualMeasure_eq_selfDualMeasure (B : BilinForm ℂ V) :
    B.complexSelfDualMeasure = ((Algebra.trace ℝ ℂ).compBilinForm B).selfDualMeasure := by
  rw [complexSelfDualMeasure]

/-- **Schwartz functions are integrable for every complex self-dual measure**; for a degenerate
form the complex self-dual measure is zero. -/
theorem integrable_complexSelfDualMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : BilinForm ℂ V) (g : 𝓢(V, G)) : Integrable g B.complexSelfDualMeasure := by
  rw [complexSelfDualMeasure_eq_selfDualMeasure]
  exact integrable_selfDualMeasure _ g

/-- The complex self-dual measure of a nondegenerate form is an additive Haar measure. -/
theorem isAddHaarMeasure_complexSelfDualMeasure {B : BilinForm ℂ V} (hB : B.Nondegenerate) :
    B.complexSelfDualMeasure.IsAddHaarMeasure :=
  isAddHaarMeasure_selfDualMeasure hB.trace_compBilinForm

omit [FiniteDimensional ℂ V] [BorelSpace V] in
/-- The transform for `ψ_ℂ` and a complex bilinear form `B` is the transform for `𝐞` and the real
form `Tr_{ℂ/ℝ} ∘ B`. -/
theorem fourierIntegral_complexTraceChar_eq (B : BilinForm ℂ V) (μ : Measure V) (f : V → E) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar μ B f =
      VectorFourier.fourierIntegral 𝐞 μ ((Algebra.trace ℝ ℂ).compBilinForm B) f := by
  ext w
  simp only [VectorFourier.fourierIntegral, TauCeti.complexTraceChar_apply,
    LinearMap.compBilinForm_apply_apply, Algebra.trace_complex_apply, Complex.neg_re, mul_neg]

omit [FiniteDimensional ℂ V] [BorelSpace V] in
/-- The transform for `ψ_ℂ` and `B.flip` is the transform for `𝐞` and the transpose of the real
form `Tr_{ℂ/ℝ} ∘ B`. -/
private theorem fourierIntegral_complexTraceChar_flip_eq (B : BilinForm ℂ V) (μ : Measure V)
    (f : V → E) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar μ B.flip f =
      VectorFourier.fourierIntegral 𝐞 μ ((Algebra.trace ℝ ℂ).compBilinForm B).flip f := by
  simp only [fourierIntegral_complexTraceChar_eq, flip_eq_linearMap_flip,
    LinearMap.flip_compBilinForm]

/-- **Fourier inversion for the complex self-dual measure**: for a nondegenerate complex bilinear
form `B`, `f` integrable with integrable transform `f̂ (y) = ∫ ψ_ℂ (-B x y) f x dx`, the transform
of `f̂` for `B.flip` at `x` is `f (-x)` whenever `f` is continuous at `-x`. -/
theorem fourierIntegral_fourierIntegral_complexSelfDualMeasure [CompleteSpace E]
    {B : BilinForm ℂ V} (hB : B.Nondegenerate) {f : V → E}
    (hf : Integrable f B.complexSelfDualMeasure)
    (hf' : Integrable
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f)
      B.complexSelfDualMeasure)
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B.flip
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f) x =
      f (-x) := by
  rw [fourierIntegral_complexTraceChar_eq] at hf'
  rw [fourierIntegral_complexTraceChar_flip_eq, fourierIntegral_complexTraceChar_eq]
  exact fourierIntegral_fourierIntegral_selfDualMeasure hB.trace_compBilinForm hf hf' hx

/-- **Fourier inversion with a single complex pairing**: `f̂̂ (x) = f (-τ x)` for the complex
self-dual measure and `ψ_ℂ`, where `B (τ x) y = B y x`, for `f` integrable with integrable
transform and continuous at `-τ x`. -/
theorem fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_transpose [CompleteSpace E]
    {B : BilinForm ℂ V} (hB : B.Nondegenerate) {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x)
    {f : V → E} (hf : Integrable f B.complexSelfDualMeasure)
    (hf' : Integrable
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f)
      B.complexSelfDualMeasure)
    {x : V} (hx : ContinuousAt f (-τ x)) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f) x =
      f (-τ x) := by
  rw [VectorFourier.fourierIntegral_eq_fourierIntegral_flip _ _ hτ, ← flip_eq_linearMap_flip]
  exact fourierIntegral_fourierIntegral_complexSelfDualMeasure hB hf hf' hx

/-- For a symmetric nondegenerate complex `B`, `f̂̂ (x) = f (-x)` for the complex self-dual
measure and `ψ_ℂ`, for `f` integrable with integrable transform, at points `x` where `f` is
continuous at `-x`. -/
theorem fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_isSymm [CompleteSpace E]
    {B : BilinForm ℂ V} (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    {f : V → E} (hf : Integrable f B.complexSelfDualMeasure)
    (hf' : Integrable
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f)
      B.complexSelfDualMeasure)
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f) x =
      f (-x) :=
  fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_transpose hB (τ := fun x : V ↦ x)
    hsymm.eq hf hf' hx

/-- For an alternating nondegenerate complex `B`, `f̂̂ (x) = f x` for the complex self-dual
measure and `ψ_ℂ`, for `f` integrable with integrable transform, at points where `f` is
continuous. -/
theorem fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_isAlt [CompleteSpace E]
    {B : BilinForm ℂ V} (hB : B.Nondegenerate) (halt : B.IsAlt)
    {f : V → E} (hf : Integrable f B.complexSelfDualMeasure)
    (hf' : Integrable
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f)
      B.complexSelfDualMeasure)
    {x : V} (hx : ContinuousAt f x) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f) x =
      f x := by
  have h := fourierIntegral_fourierIntegral_complexSelfDualMeasure_of_transpose hB
    (τ := fun x : V ↦ -x) (fun x y ↦ by rw [LinearMap.map_neg₂, halt.neg_eq]) hf hf' (x := x)
    (by simpa using hx)
  simpa using h

/-- **Uniqueness of the complex self-dual measure**, as in `eq_selfDualMeasure`. -/
theorem eq_complexSelfDualMeasure [CompleteSpace E] {B : BilinForm ℂ V}
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → E} (hf : Integrable f μ)
    (hf' : Integrable (VectorFourier.fourierIntegral TauCeti.complexTraceChar μ B f) μ) {x : V}
    (hx : ContinuousAt f (-x)) (hfx : f (-x) ≠ 0)
    (h : VectorFourier.fourierIntegral TauCeti.complexTraceChar μ B.flip
      (VectorFourier.fourierIntegral TauCeti.complexTraceChar μ B f) x = f (-x)) :
    μ = B.complexSelfDualMeasure := by
  rw [fourierIntegral_complexTraceChar_flip_eq, fourierIntegral_complexTraceChar_eq] at h
  rw [fourierIntegral_complexTraceChar_eq] at hf'
  exact eq_selfDualMeasure hB.trace_compBilinForm μ hf hf' hx hfx h

omit [BorelSpace V] in
/-- **Changing a complex pairing by `A`**: the complex self-dual measure of `(x, y) ↦ B (A x) y`
is `|det A|_ℂ ^ (1 / 2) = |det A|` times that of `B`, where `|z|_ℂ = |z| ^ 2` is the normalized
absolute value of `ℂ`. -/
theorem complexSelfDualMeasure_compLeft (B : BilinForm ℂ V) (A : V →ₗ[ℂ] V) :
    (B.compLeft A).complexSelfDualMeasure =
      ((‖LinearMap.det A‖₊ : ℝ≥0) : ℝ≥0∞) • B.complexSelfDualMeasure := by
  have h : (Algebra.trace ℝ ℂ).compBilinForm (B.compLeft A) =
      ((Algebra.trace ℝ ℂ).compBilinForm B).compLeft (A.restrictScalars ℝ) := by
    ext
    simp [compLeft_apply]
  have hsqrt : NNReal.sqrt ‖Complex.normSq (LinearMap.det A)‖₊ = ‖LinearMap.det A‖₊ := by
    ext
    simp [Complex.normSq_eq_norm_sq]
  rw [complexSelfDualMeasure, h, selfDualMeasure_compLeft, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply, hsqrt, complexSelfDualMeasure]

omit [BorelSpace V] in
/-- **Rescaling a complex pairing by `a`** rescales the complex self-dual measure by
`|a|_ℂ ^ (dim V / 2) = |a| ^ dim V`. -/
theorem complexSelfDualMeasure_smul (B : BilinForm ℂ V) (a : ℂ) :
    (a • B).complexSelfDualMeasure =
      ((‖a‖₊ ^ Module.finrank ℂ V : ℝ≥0) : ℝ≥0∞) • B.complexSelfDualMeasure := by
  have h : a • B = B.compLeft (a • LinearMap.id) := by
    ext
    simp [compLeft_apply]
  rw [h, complexSelfDualMeasure_compLeft, LinearMap.det_smul, LinearMap.det_id, mul_one,
    nnNorm_pow]

/-- **Twice Lebesgue measure on `ℂ` is the self-dual measure of `(z, w) ↦ z w`** for `ψ_ℂ`. -/
theorem complexSelfDualMeasure_mul :
    complexSelfDualMeasure (LinearMap.mul ℂ ℂ) = (2 : ℝ≥0∞) • volume := by
  have hB : (LinearMap.mul ℂ ℂ).Nondegenerate :=
    ⟨fun x hx ↦ by simpa using hx 1, fun y hy ↦ by simpa using hy 1⟩
  have := Measure.IsAddHaarMeasure.smul (volume : Measure ℂ) (c := 2) (by simp) (by simp)
  set g : 𝓢(ℂ, ℂ) := SchwartzMap.gaussian (b := ((2 * π : ℝ) : ℂ)) (by simp [Real.pi_pos])
  have hg : ⇑g = fun z : ℂ ↦ Complex.exp (-(2 * π) * ‖z‖ ^ 2) := by
    rw [SchwartzMap.coe_gaussian]
    push_cast
    ring_nf
  have hF : VectorFourier.fourierIntegral TauCeti.complexTraceChar ((2 : ℝ≥0∞) • volume)
      (LinearMap.mul ℂ ℂ) g = g := by
    rw [hg]
    exact funext fun w ↦ TauCeti.fourierIntegral_complexTraceChar_gaussian w
  have hgi : Integrable g ((2 : ℝ≥0∞) • volume) := g.integrable.smul_measure (by simp)
  have hflip : LinearMap.BilinForm.flip (LinearMap.mul ℂ ℂ) = LinearMap.mul ℂ ℂ := by
    ext
    simp
  refine (eq_complexSelfDualMeasure hB _ hgi (by rw [hF]; exact hgi) (x := 0)
    g.continuous.continuousAt (by simp [g]) ?_).symm
  rw [hflip, hF, hF, neg_zero]

end Complex

end LinearMap.BilinForm
