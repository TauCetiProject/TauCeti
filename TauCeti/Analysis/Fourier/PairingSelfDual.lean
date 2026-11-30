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
public import TauCeti.Analysis.Fourier.ArchimedeanSelfDual

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.MeasureTheory.Integral.Bochner.Affine

/-!
# Self-dual measures for a nondegenerate pairing on a real or complex vector space

Let `V` be a finite-dimensional real vector space and `B` a nondegenerate real bilinear form on
`V`. For a Haar measure `dx` on `V`, the Fourier transform for the pairing `ψ_ℝ (B x y)`, with
`ψ_ℝ (t) = exp (2πi t)` (`𝐞`), is Mathlib's

`f̂ (y) = VectorFourier.fourierIntegral 𝐞 dx B f y = ∫ 𝐞 (-B x y) f x dx`.

This file constructs the **self-dual measure** `B.selfDualMeasure`, the unique Haar measure for
which the transform for `B.flip` inverts the transform for `B` up to `x ↦ -x`, and its analogue
`TauCeti.complexSelfDualMeasure` for a complex bilinear form and the character
`ψ_ℂ = 𝐞 ∘ Tr_{ℂ/ℝ}` (`TauCeti.complexTraceChar`). These are the archimedean cases of the self-dual
measures of Tate's thesis, for a general pairing in place of `(x, y) ↦ x y`.

## Construction

Fix the reference form `⟪e x, e y⟫` and the reference measure `e⁻¹_* dx` for the Euclidean
coordinates `e = toEuclidean`. For these, the transform is Mathlib's `𝓕` in coordinates and
inversion is `MeasureTheory.Integrable.fourierInv_fourier_eq`. Every `B` is
`(x, y) ↦ ⟪e (A x), e y⟫` for a unique linear `A`, the Gram operator `B.gramOperator`, invertible
exactly when `B` is nondegenerate. Precomposing the pairing with `A` multiplies the transform by
`|det A|⁻¹` (`fourierIntegral_compLeft`) and rescaling the measure by `c` multiplies the double
transform by `c ^ 2` (`fourierIntegral_fourierIntegral_smul_measure`), so
`B.selfDualMeasure = |det A| ^ (1 / 2) • e⁻¹_* dx` satisfies Fourier inversion, and the
`c ^ 2` law gives uniqueness among Haar measures. Neither Pontryagin duality nor the identification
of the dual of `V` with `V` is used.

With a single pairing the double transform is `f̂̂ (x) = f (-τ x)`, where `B (τ x) y = B y x`, since
the transform for `B` at `z` is the transform for `B.flip` at `τ z`; for symmetric `B` this is
`f (-x)` and for alternating `B` it is `f`.

## Main definitions

* `LinearMap.BilinForm.selfDualMeasure`: the self-dual measure of a real bilinear form.
* `LinearMap.BilinForm.schwartzFourier`: the transform for the self-dual measure, as a continuous
  linear map of the Schwartz space `𝓢(V, E)`.
* `TauCeti.complexSelfDualMeasure`: the self-dual measure of a complex bilinear form for `ψ_ℂ`,
  that of the real form `Tr_{ℂ/ℝ} ∘ B`.

## Main results

* `LinearMap.BilinForm.fourierIntegral_fourierIntegral_selfDualMeasure`: Fourier inversion for
  `B` and `B.flip`, for `f` integrable with integrable transform, at points of continuity.
* `LinearMap.BilinForm.fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose`:
  `f̂̂ (x) = f (-τ x)`, with the symmetric and alternating cases `..._of_symm`, `..._of_alt`.
* `LinearMap.BilinForm.eq_selfDualMeasure`: a Haar measure satisfying inversion for one function
  `f` at one point `x` with `f (-x) ≠ 0` is the self-dual measure.
* `LinearMap.BilinForm.fourierIntegral_fourierIntegral_smul_measure`: rescaling the measure by
  `c` multiplies the double transform by `c ^ 2`.
* `LinearMap.BilinForm.selfDualMeasure_compLeft`: replacing `B` by `(x, y) ↦ B (A x) y` multiplies
  the self-dual measure by `|det A| ^ (1 / 2)`; `selfDualMeasure_smul`: replacing `B` by `a • B`
  multiplies it by `|a| ^ (dim V / 2)`.
* `LinearMap.BilinForm.bijective_schwartzFourier`, `schwartzFourier_schwartzFourier`: the transform
  is a linear bijection of `𝓢(V, E)` with `f̂̂ (x) = f (-τ x)`.
* `LinearMap.BilinForm.selfDualMeasure_innerₗ`, `selfDualMeasure_mul_real`: Lebesgue measure is
  the self-dual measure of an inner product, in particular of the coordinate pairing on
  `EuclideanSpace ℝ ι`, and of `(x, y) ↦ x y` on `ℝ`.
* `TauCeti.fourierIntegral_fourierIntegral_complexSelfDualMeasure`,
  `TauCeti.eq_complexSelfDualMeasure`: inversion and uniqueness over `ℂ`.
* `TauCeti.complexSelfDualMeasure_comp`, `TauCeti.complexSelfDualMeasure_smul`: over `ℂ` the
  factors are `|det A|_ℂ ^ (1 / 2) = |det A|` and `|a|_ℂ ^ (dim V / 2) = |a| ^ dim V`, for the
  normalized absolute value `|z|_ℂ = |z| ^ 2`.
* `TauCeti.complexSelfDualMeasure_mul`: the complex self-dual measure of `(z, w) ↦ z w` is
  `2 dx dy`, as in `TauCeti.fourierIntegral_fourierIntegral_complexTraceChar`.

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

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Rescaling the measure and changing the pairing -/

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Rescaling the measure by `c` rescales the transform by `c`. -/
theorem fourierIntegral_smul_measure (μ : Measure V) (B : BilinForm ℝ V) (c : ℝ≥0)
    (f : V → E) (w : V) :
    VectorFourier.fourierIntegral 𝐞 ((c : ℝ≥0∞) • μ) B f w =
      (c : ℂ) • VectorFourier.fourierIntegral 𝐞 μ B f w := by
  rw [VectorFourier.fourierIntegral, integral_smul_measure, ENNReal.coe_toReal,
    VectorFourier.fourierIntegral, ← Complex.coe_smul]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- **Rescaling the measure by `c` multiplies the double transform by `c ^ 2`.** -/
theorem fourierIntegral_fourierIntegral_smul_measure (μ : Measure V) (B B' : BilinForm ℝ V)
    (c : ℝ≥0) (f : V → E) (x : V) :
    VectorFourier.fourierIntegral 𝐞 ((c : ℝ≥0∞) • μ) B'
        (VectorFourier.fourierIntegral 𝐞 ((c : ℝ≥0∞) • μ) B f) x =
      ((c : ℂ) ^ 2) • VectorFourier.fourierIntegral 𝐞 μ B' (VectorFourier.fourierIntegral 𝐞 μ B f) x
      := by
  rw [fourierIntegral_smul_measure,
    show VectorFourier.fourierIntegral 𝐞 ((c : ℝ≥0∞) • μ) B f =
      (c : ℂ) • VectorFourier.fourierIntegral 𝐞 μ B f from
      funext fun w ↦ fourierIntegral_smul_measure μ B c f w,
    VectorFourier.fourierIntegral_const_smul, Pi.smul_apply, smul_smul, sq]

/-- **Changing the pairing.** For a linear automorphism `A`, the transform for the pairing
`(x, y) ↦ B (A x) y` is `|det A|⁻¹` times the transform of `f ∘ A⁻¹` for `B`. -/
theorem fourierIntegral_compLeft (μ : Measure V) [μ.IsAddHaarMeasure] (B : BilinForm ℝ V)
    (A : V ≃ₗ[ℝ] V) (f : V → E) (w : V) :
    VectorFourier.fourierIntegral 𝐞 μ (B.compLeft (A : V →ₗ[ℝ] V)) f w =
      |LinearMap.det (A : V →ₗ[ℝ] V)|⁻¹ • VectorFourier.fourierIntegral 𝐞 μ B (f ∘ A.symm) w := by
  have h := Measure.integral_comp_linearMap μ (fun x ↦ 𝐞 (-B x w) • f (A.symm x))
    (A : V →ₗ[ℝ] V)
  simpa [VectorFourier.fourierIntegral, compLeft_apply] using h

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The transposed pairing of `(x, y) ↦ B (A x) y` evaluates the transform for `B.flip` at
`A z`. -/
theorem fourierIntegral_flip_compLeft (μ : Measure V) (B : BilinForm ℝ V) (A : V →ₗ[ℝ] V)
    (g : V → E) (z : V) :
    VectorFourier.fourierIntegral 𝐞 μ (B.compLeft A).flip g z =
      VectorFourier.fourierIntegral 𝐞 μ B.flip g (A z) := by
  simp [VectorFourier.fourierIntegral, compLeft_apply]

/-! ### A reference Euclidean structure -/

variable (V) in
/-- The reference Euclidean form `(x, y) ↦ ⟪toEuclidean x, toEuclidean y⟫` on `V`, used to
construct the self-dual measure of a general pairing. -/
def referenceForm : BilinForm ℝ V :=
  (innerₗ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))).compl₁₂
    (toEuclidean : V ≃L[ℝ] _).toLinearEquiv.toLinearMap
    (toEuclidean : V ≃L[ℝ] _).toLinearEquiv.toLinearMap

variable (V) in
/-- The reference Haar measure on `V`: Lebesgue measure transported by `toEuclidean`. -/
def referenceMeasure : Measure V :=
  Measure.map (toEuclidean : V ≃L[ℝ] _).symm volume

omit [MeasurableSpace V] [BorelSpace V] in
/-- The reference form is the inner product in Euclidean coordinates. -/
theorem referenceForm_apply (x y : V) :
    referenceForm V x y = ⟪toEuclidean x, toEuclidean y⟫ := by
  simp [referenceForm]

/-- The reference measure is an additive Haar measure. -/
instance : (referenceMeasure V).IsAddHaarMeasure :=
  (toEuclidean : V ≃L[ℝ] _).symm.isAddHaarMeasure_map volume

omit [MeasurableSpace V] [BorelSpace V] in
/-- The reference form is symmetric. -/
theorem referenceForm_flip : (referenceForm V).flip = referenceForm V := by
  ext x y
  simp [referenceForm_apply, real_inner_comm]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The reference form is nondegenerate. -/
theorem referenceForm_nondegenerate : (referenceForm V).Nondegenerate :=
  ⟨fun x hx ↦ by simpa [referenceForm_apply] using hx x,
    fun y hy ↦ by simpa [referenceForm_apply] using hy y⟩

/-- The transform for the reference form and measure is Mathlib's `𝓕` in Euclidean
coordinates. -/
theorem fourierIntegral_referenceForm (f : V → E) (w : V) :
    VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f w =
      𝓕 (f ∘ (toEuclidean : V ≃L[ℝ] _).symm) (toEuclidean w) := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  rw [VectorFourier.fourierIntegral, referenceMeasure,
    show (e.symm : _ → V) = e.symm.toHomeomorph.toMeasurableEquiv from rfl,
    integral_map_equiv, fourier_eq]
  simp [e, referenceForm_apply]

omit [NormedSpace ℂ E] in
/-- Integrability for the reference measure is integrability in Euclidean coordinates. -/
theorem integrable_referenceMeasure_iff {f : V → E} :
    Integrable f (referenceMeasure V) ↔ Integrable (f ∘ (toEuclidean : V ≃L[ℝ] _).symm) := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  rw [referenceMeasure, show (e.symm : _ → V) = e.symm.toHomeomorph.toMeasurableEquiv from rfl,
    integrable_map_equiv]

/-- **Fourier inversion for the reference form and measure.** -/
theorem fourierIntegral_fourierIntegral_referenceForm [CompleteSpace E] {f : V → E}
    (hf : Integrable f (referenceMeasure V))
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f)
      (referenceMeasure V))
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V).flip
      (VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) f) x = f (-x) := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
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
  have hG : 𝓕 g ∘ e ∘ e.symm = 𝓕 g := by
    funext y
    simp
  rw [referenceForm_flip, hF, fourierIntegral_referenceForm]
  change 𝓕 (𝓕 g ∘ e ∘ e.symm) (e x) = f (-x)
  rw [hG, ← neg_neg (e x), ← fourierInv_eq_fourier_neg, hg.fourierInv_fourier_eq hg' hgx]
  simp [g, e]


omit [NormedSpace ℂ E] in
/-- Precomposition with a linear automorphism preserves integrability for an additive Haar
measure. -/
theorem _root_.MeasureTheory.Integrable.comp_linearEquiv {μ : Measure V} [μ.IsAddHaarMeasure]
    {f : V → E} (hf : Integrable f μ) (A : V ≃ₗ[ℝ] V) : Integrable (f ∘ A) μ := by
  let A' : V ≃L[ℝ] V := A.toContinuousLinearEquiv
  have hmap : Integrable f (Measure.map A'.toHomeomorph.toMeasurableEquiv μ) := by
    change Integrable f (Measure.map (A : V →ₗ[ℝ] V) μ)
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ (LinearEquiv.isUnit_det' A).ne_zero]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_equiv _ f).1 hmap

/-! ### The Gram operator and the self-dual measure -/

/-- The **Gram operator** of `B` relative to the reference form: the linear map `A` with
`B x y = referenceForm V (A x) y`. It is invertible exactly when `B` is nondegenerate. -/
def gramOperator (B : BilinForm ℝ V) : V →ₗ[ℝ] V :=
  ((referenceForm V).toDual referenceForm_nondegenerate).symm.toLinearMap ∘ₗ
    (B : V →ₗ[ℝ] Module.Dual ℝ V)

omit [MeasurableSpace V] [BorelSpace V] in
/-- The defining property of the Gram operator. -/
@[simp]
theorem referenceForm_gramOperator (B : BilinForm ℝ V) (x y : V) :
    referenceForm V (B.gramOperator x) y = B x y := by
  simp [gramOperator]

omit [MeasurableSpace V] [BorelSpace V] in
/-- `B` is the reference form precomposed in the first variable with its Gram operator. -/
theorem compLeft_gramOperator (B : BilinForm ℝ V) :
    (referenceForm V).compLeft B.gramOperator = B := by
  ext x y
  simp [compLeft_apply]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Gram operator of a nondegenerate form is injective. -/
theorem gramOperator_injective {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    Function.Injective B.gramOperator := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ hB.1 x fun y ↦ ?_
  rw [← referenceForm_gramOperator, hx, map_zero, LinearMap.zero_apply]

/-- The Gram operator of a nondegenerate form, as a linear automorphism. -/
def gramEquiv {B : BilinForm ℝ V} (hB : B.Nondegenerate) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofInjectiveEndo _ (gramOperator_injective hB)

omit [MeasurableSpace V] [BorelSpace V] in
/-- The underlying linear map of `gramEquiv hB` is the Gram operator. -/
theorem coe_gramEquiv {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    (gramEquiv hB : V →ₗ[ℝ] V) = B.gramOperator :=
  LinearMap.ext fun x ↦ congrFun (LinearEquiv.coe_ofInjectiveEndo _ _) x

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Gram operator of a nondegenerate form has nonzero determinant. -/
theorem det_gramOperator_ne_zero {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    LinearMap.det B.gramOperator ≠ 0 := by
  rw [← coe_gramEquiv hB]
  exact (LinearEquiv.isUnit_det' _).ne_zero

/-- **The self-dual measure** of a bilinear form `B` on a finite-dimensional real vector space
`V`: `|det A| ^ (1 / 2)` times the reference measure, for `A` the Gram operator of `B`. For `B`
nondegenerate it is the unique Haar measure for which the transform
`f̂ (y) = ∫ 𝐞 (-B x y) f x dx` and the transform for `B.flip` are inverse up to `x ↦ -x`
(`fourierIntegral_fourierIntegral_selfDualMeasure`, `eq_selfDualMeasure`). -/
def selfDualMeasure (B : BilinForm ℝ V) : Measure V :=
  ((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ≥0) : ℝ≥0∞) • referenceMeasure V

/-- The self-dual measure of a nondegenerate form is an additive Haar measure. -/
theorem isAddHaarMeasure_selfDualMeasure {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    B.selfDualMeasure.IsAddHaarMeasure := by
  have : (NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ≥0) ≠ 0 := by
    simpa using det_gramOperator_ne_zero hB
  rw [selfDualMeasure]
  exact Measure.IsAddHaarMeasure.smul _ (by simpa using this) ENNReal.coe_ne_top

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
  set s : ℝ≥0 := NNReal.sqrt ‖LinearMap.det (A : V →ₗ[ℝ] V)‖₊ with hs_def
  set d : ℝ := |LinearMap.det (A : V →ₗ[ℝ] V)| with hd_def
  have hd : d ≠ 0 := abs_ne_zero.2 (LinearEquiv.isUnit_det' A).ne_zero
  have hs : s ≠ 0 := by simpa [hs_def] using (LinearEquiv.isUnit_det' A).ne_zero
  have hsd : (s : ℝ) * s = d := by
    simp [hs_def, hd_def, Real.coe_sqrt, Real.mul_self_sqrt (abs_nonneg _)]
  have hint : ∀ g : V → E, Integrable g ((s : ℝ≥0∞) • referenceMeasure V) ↔
      Integrable g (referenceMeasure V) := fun g ↦
    integrable_smul_measure (by simpa using hs) ENNReal.coe_ne_top
  set k : ℂ := (s : ℂ) * ((d⁻¹ : ℝ) : ℂ)
  have hk : k ≠ 0 := by simp [k, hs, hd]
  obtain ⟨G, hGdef⟩ : ∃ G, G =
      VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V) (f ∘ A.symm) :=
    ⟨_, rfl⟩
  have hF : VectorFourier.fourierIntegral 𝐞 ((s : ℝ≥0∞) • referenceMeasure V)
      ((referenceForm V).compLeft (A : V →ₗ[ℝ] V)) f = k • G := by
    funext w
    rw [fourierIntegral_smul_measure, fourierIntegral_compLeft, ← Complex.coe_smul, smul_smul,
      Pi.smul_apply, hGdef]
  have hg : Integrable (f ∘ A.symm) (referenceMeasure V) := ((hint f).1 hf).comp_linearEquiv _
  have hG : Integrable (VectorFourier.fourierIntegral 𝐞 (referenceMeasure V) (referenceForm V)
      (f ∘ A.symm)) (referenceMeasure V) := by
    rw [← hGdef]
    have h := ((hint _).1 hf').smul k⁻¹
    rwa [hF, smul_smul, inv_mul_cancel₀ hk, one_smul] at h
  have hgx : ContinuousAt (f ∘ A.symm) (-(A x)) := by
    refine ContinuousAt.comp ?_ (LinearMap.continuous_of_finiteDimensional _).continuousAt
    simpa using hx
  rw [hF, fourierIntegral_smul_measure, fourierIntegral_flip_compLeft,
    VectorFourier.fourierIntegral_const_smul, Pi.smul_apply, hGdef, LinearEquiv.coe_coe,
    fourierIntegral_fourierIntegral_referenceForm hg hG hgx, smul_smul]
  have h1 : (s : ℂ) * k = 1 := by
    simp only [k, ← mul_assoc]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hsd, mul_inv_cancel₀ hd, Complex.ofReal_one]
  simp [h1]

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
integrable transform, continuous at `-x` and with `f (-x) ≠ 0`, then `μ` is the self-dual measure:
rescaling `μ` by `c` multiplies the double transform by `c ^ 2`. -/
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
  have hint : ∀ g : V → E, Integrable g ((c : ℝ≥0∞) • B.selfDualMeasure) ↔
      Integrable g B.selfDualMeasure := fun g ↦
    integrable_smul_measure (by simpa using hc) ENNReal.coe_ne_top
  rw [hμ] at hf hf' h
  have hF : VectorFourier.fourierIntegral 𝐞 ((c : ℝ≥0∞) • B.selfDualMeasure) B f =
      (c : ℂ) • VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f :=
    funext fun w ↦ fourierIntegral_smul_measure _ B c f w
  have hf'' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f)
      B.selfDualMeasure := by
    have h' := ((hint _).1 hf').smul (c : ℂ)⁻¹
    rwa [hF, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc), one_smul] at h'
  rw [fourierIntegral_fourierIntegral_smul_measure,
    fourierIntegral_fourierIntegral_selfDualMeasure hB ((hint f).1 hf) hf'' hx] at h
  have hc2 : ((c : ℝ) : ℂ) ^ 2 = 1 :=
    smul_left_injective ℂ hfx (h.trans (one_smul ℂ _).symm)
  have hc1 : (c : ℝ) = 1 := by
    have : (c : ℝ) ^ 2 = 1 := by exact_mod_cast hc2
    exact (pow_eq_one_iff_of_nonneg c.coe_nonneg two_ne_zero).1 this
  rw [hμ, show c = 1 from NNReal.coe_eq_one.1 hc1, ENNReal.coe_one, one_smul]

/-! ### The transposition `τ` -/

omit [MeasurableSpace V] [BorelSpace V] in
/-- For a nondegenerate `B` there is a linear automorphism `τ` with `B (τ x) y = B y x`. -/
theorem exists_transpose {B : BilinForm ℝ V} (hB : B.Nondegenerate) :
    ∃ τ : V ≃ₗ[ℝ] V, ∀ x y, B (τ x) y = B y x := by
  let τ : V →ₗ[ℝ] V := (B.toDual hB).symm.toLinearMap ∘ₗ (B.flip : V →ₗ[ℝ] Module.Dual ℝ V)
  have hτ : ∀ x y, B (τ x) y = B y x := fun x y ↦ by simp [τ]
  have hinj : Function.Injective τ := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ hB.2 x fun y ↦ ?_
    rw [← hτ, hx, map_zero, LinearMap.zero_apply]
  exact ⟨LinearEquiv.ofInjectiveEndo τ hinj, hτ⟩

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- If `B (τ x) y = B y x`, the transform for `B` at `z` is the transform for `B.flip` at
`τ z`. -/
theorem fourierIntegral_eq_fourierIntegral_flip (μ : Measure V) {B : BilinForm ℝ V}
    {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x) (g : V → E) (z : V) :
    VectorFourier.fourierIntegral 𝐞 μ B g z = VectorFourier.fourierIntegral 𝐞 μ B.flip g (τ z) := by
  simp [VectorFourier.fourierIntegral, hτ]

/-- **Fourier inversion with a single pairing**: `f̂̂ (x) = f (-τ x)` for the self-dual measure,
where `B (τ x) y = B y x`. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose [CompleteSpace E]
    {B : BilinForm ℝ V} (hB : B.Nondegenerate) {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x)
    {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f (-τ x)) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f (-τ x) := by
  rw [fourierIntegral_eq_fourierIntegral_flip _ hτ]
  exact fourierIntegral_fourierIntegral_selfDualMeasure hB hf hf' hx

/-- For a symmetric nondegenerate `B`, `f̂̂ (x) = f (-x)`. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure_of_symm [CompleteSpace E]
    {B : BilinForm ℝ V} (hB : B.Nondegenerate) (hsymm : ∀ x y, B x y = B y x)
    {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f (-x) :=
  fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB (τ := fun x : V ↦ x)
    (fun x y ↦ hsymm x y) hf hf' hx

/-- For an alternating nondegenerate `B`, `f̂̂ = f`. -/
theorem fourierIntegral_fourierIntegral_selfDualMeasure_of_alt [CompleteSpace E]
    {B : BilinForm ℝ V} (hB : B.Nondegenerate) (halt : ∀ x y, B x y = -B y x)
    {f : V → E} (hf : Integrable f B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) B.selfDualMeasure)
    {x : V} (hx : ContinuousAt f x) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B
      (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f) x = f x := by
  have h := fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB (τ := fun x : V ↦ -x)
    (fun x y ↦ by rw [LinearMap.map_neg₂, halt, neg_neg]) hf hf' (x := x)
    (by simpa using hx)
  simpa using h

/-! ### Changing the pairing -/

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Gram operator of `(x, y) ↦ B (A x) y` is that of `B` composed with `A`. -/
theorem gramOperator_compLeft (B : BilinForm ℝ V) (A : V →ₗ[ℝ] V) :
    (B.compLeft A).gramOperator = B.gramOperator ∘ₗ A := by
  ext x
  simp only [gramOperator, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  congr 1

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
theorem fourierIntegral_selfDualMeasure_eq {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    (f : V → E) (w : V) :
    VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f w =
      (((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ)⁻¹ : ℝ) : ℂ) •
        𝓕 (f ∘ (gramEquiv hB).symm ∘ (toEuclidean : V ≃L[ℝ] _).symm) (toEuclidean w) := by
  have hB' : (referenceForm V).compLeft (gramEquiv hB : V →ₗ[ℝ] V) = B := by
    rw [coe_gramEquiv, compLeft_gramOperator]
  have hd := det_gramOperator_ne_zero hB
  calc VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f w
      = VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure
          ((referenceForm V).compLeft (gramEquiv hB : V →ₗ[ℝ] V)) f w := by rw [hB']
    _ = _ := by
      rw [selfDualMeasure, fourierIntegral_smul_measure, fourierIntegral_compLeft,
        fourierIntegral_referenceForm, ← Complex.coe_smul, smul_smul, coe_gramEquiv]
      congr 1
      have hs : (NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ) ≠ 0 := by simpa using hd
      have hsq : (NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ) ^ 2 =
          |LinearMap.det B.gramOperator| := by
        simp [Real.sq_sqrt (abs_nonneg _)]
      rw [← hsq]
      push_cast
      field_simp [hs]

/-- **The transform for the self-dual measure on Schwartz space**, for a nondegenerate `B`:
`f ↦ (y ↦ ∫ 𝐞 (-B x y) f x dx)`, as a continuous linear map of `𝓢(V, E)`
(`coe_schwartzFourier`). -/
def schwartzFourier {B : BilinForm ℝ V} (hB : B.Nondegenerate) : 𝓢(V, E) →L[ℂ] 𝓢(V, E) :=
  (((NNReal.sqrt ‖LinearMap.det B.gramOperator‖₊ : ℝ)⁻¹ : ℝ) : ℂ) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEuclidean : V ≃L[ℝ] _)) ∘L
      (SchwartzMap.fourierTransformCLM ℂ) ∘L
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        ((toEuclidean : V ≃L[ℝ] _).symm.trans (gramEquiv hB).toContinuousLinearEquiv.symm)))

/-- `schwartzFourier hB f` is the transform of `f` for `B` and the self-dual measure. -/
@[simp]
theorem coe_schwartzFourier {B : BilinForm ℝ V} (hB : B.Nondegenerate) (f : 𝓢(V, E)) :
    ⇑(schwartzFourier hB f) = VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f := by
  funext w
  rw [fourierIntegral_selfDualMeasure_eq hB]
  rfl

/-- **Fourier inversion on Schwartz space**: `f̂̂ (x) = f (-τ x)` for `B (τ x) y = B y x`. -/
theorem schwartzFourier_schwartzFourier [CompleteSpace E] {B : BilinForm ℝ V}
    (hB : B.Nondegenerate) {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x) (f : 𝓢(V, E)) (x : V) :
    schwartzFourier hB (schwartzFourier hB f) x = f (-τ x) := by
  have := isAddHaarMeasure_selfDualMeasure hB
  rw [coe_schwartzFourier, coe_schwartzFourier]
  refine fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB hτ f.integrable ?_
    f.continuous.continuousAt
  rw [← coe_schwartzFourier hB]
  exact SchwartzMap.integrable _

/-- **The transform for the self-dual measure is a linear bijection of Schwartz space.** -/
theorem bijective_schwartzFourier [CompleteSpace E] {B : BilinForm ℝ V}
    (hB : B.Nondegenerate) : Function.Bijective (schwartzFourier (E := E) hB) := by
  obtain ⟨τ, hτ⟩ := exists_transpose hB
  let ρ : V ≃L[ℝ] V := (τ.trans (LinearEquiv.neg ℝ)).toContinuousLinearEquiv
  have hρ : ∀ x, ρ x = -τ x := fun x ↦ rfl
  have h2 : ∀ f : 𝓢(V, E), schwartzFourier hB (schwartzFourier hB f) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ρ f := fun f ↦ by
    ext x
    rw [schwartzFourier_schwartzFourier hB hτ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, hρ]
  refine ⟨fun f g hfg ↦ ?_, fun g ↦ ?_⟩
  · have h := congrArg (schwartzFourier hB) hfg
    rw [h2, h2] at h
    ext x
    simpa using congrArg (fun φ : 𝓢(V, E) ↦ φ (ρ.symm x)) h
  · refine ⟨schwartzFourier hB (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ρ.symm g), ?_⟩
    rw [h2]
    ext x
    simp

/-! ### Examples -/

/-- On a real inner product space the Gaussian `exp (-π ‖v‖ ^ 2)` is its own transform. -/
private theorem fourier_gaussian_pi {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (w : F) :
    𝓕 (fun v : F ↦ Complex.exp (-π * ‖v‖ ^ 2)) w = Complex.exp (-π * ‖w‖ ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [fourier_gaussian_innerProductSpace (by simp [Real.pi_pos]), div_self hπ, Complex.one_cpow,
    one_mul]
  congr 1
  field_simp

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
  set g : F → ℂ := fun v ↦ Complex.exp (-π * ‖v‖ ^ 2)
  have hF : VectorFourier.fourierIntegral 𝐞 volume (innerₗ F) g = g :=
    funext fun w ↦ fourier_gaussian_pi w
  have hg : Integrable g := by
    have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (π : ℂ)) (by simp [Real.pi_pos]) 0 (0 : F)
    simpa [g, neg_mul] using this
  refine (eq_selfDualMeasure hB volume hg (by rw [hF]; exact hg) (x := 0) (by fun_prop)
    (by simp [g]) ?_).symm
  rw [hflip, hF, hF, neg_zero]

/-- **Lebesgue measure on `ℝ` is the self-dual measure of `(x, y) ↦ x y`.** -/
theorem selfDualMeasure_mul_real : selfDualMeasure (LinearMap.mul ℝ ℝ) = volume := by
  have h : LinearMap.mul ℝ ℝ = innerₗ ℝ :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [mul_comm]
  rw [h, selfDualMeasure_innerₗ]

end LinearMap.BilinForm

/-! ### The complex case -/

namespace TauCeti

open LinearMap.BilinForm

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The self-dual measure of a complex bilinear form** `B` for the character
`ψ_ℂ = 𝐞 ∘ Tr_{ℂ/ℝ}`: the self-dual measure of the real form `Tr_{ℂ/ℝ} ∘ B`, since
`ψ_ℂ (B x y) = 𝐞 (Tr_{ℂ/ℝ} (B x y))`. -/
def complexSelfDualMeasure (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) : Measure V :=
  selfDualMeasure ((B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ))

omit [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
private theorem restrictScalars_compr₂_trace_apply (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (x y : V) :
    (B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ) x y = 2 * (B x y).re := by
  simp [Algebra.trace_complex_apply]

omit [FiniteDimensional ℂ V] [BorelSpace V] in
/-- The transform for `ψ_ℂ` and a complex bilinear form `B` is the transform for `𝐞` and the real
form `Tr_{ℂ/ℝ} ∘ B`. -/
theorem fourierIntegral_complexTraceChar_eq (μ : Measure V) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (f : V → E) (w : V) :
    VectorFourier.fourierIntegral complexTraceChar μ B f w =
      VectorFourier.fourierIntegral 𝐞 μ ((B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ))
        f w := by
  simp only [VectorFourier.fourierIntegral, complexTraceChar_apply,
    restrictScalars_compr₂_trace_apply, Complex.neg_re, mul_neg]

omit [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
/-- `Tr_{ℂ/ℝ} ∘ B` is nondegenerate when `B` is. -/
theorem nondegenerate_restrictScalars_compr₂_trace {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ}
    (hB : B.Nondegenerate) :
    ((B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ)).Nondegenerate := by
  have key : ∀ z : ℂ, (∀ u : ℂ, (u * z).re = 0) → z = 0 := fun z hz ↦ by
    have h1 := hz 1
    have h2 := hz Complex.I
    simp only [one_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, neg_eq_zero] at h1 h2
    exact Complex.ext h1 h2
  refine ⟨fun x hx ↦ hB.1 x fun y ↦ key _ fun u ↦ ?_, fun y hy ↦ hB.2 y fun x ↦ key _ fun u ↦ ?_⟩
  · have := hx (u • y)
    rw [restrictScalars_compr₂_trace_apply, map_smul, smul_eq_mul] at this
    linarith
  · have := hy (u • x)
    rw [restrictScalars_compr₂_trace_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    linarith

/-- **Fourier inversion for the complex self-dual measure**: for a nondegenerate complex bilinear
form `B`, `f` integrable with integrable transform `f̂ (y) = ∫ ψ_ℂ (-B x y) f x dx`, the transform
of `f̂` for `B.flip` at `x` is `f (-x)` whenever `f` is continuous at `-x`. -/
theorem fourierIntegral_fourierIntegral_complexSelfDualMeasure [CompleteSpace E]
    {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hB : B.Nondegenerate) {f : V → E}
    (hf : Integrable f (complexSelfDualMeasure B))
    (hf' : Integrable
      (VectorFourier.fourierIntegral complexTraceChar (complexSelfDualMeasure B) B f)
      (complexSelfDualMeasure B))
    {x : V} (hx : ContinuousAt f (-x)) :
    VectorFourier.fourierIntegral complexTraceChar (complexSelfDualMeasure B) B.flip
      (VectorFourier.fourierIntegral complexTraceChar (complexSelfDualMeasure B) B f) x =
      f (-x) := by
  have hF : VectorFourier.fourierIntegral complexTraceChar (complexSelfDualMeasure B) B f =
      VectorFourier.fourierIntegral 𝐞 (complexSelfDualMeasure B)
        ((B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ)) f :=
    funext (fourierIntegral_complexTraceChar_eq _ B f)
  have hflip : (B.flip.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ) =
      LinearMap.BilinForm.flip ((B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ)) := by
    ext
    simp
  rw [fourierIntegral_complexTraceChar_eq, hflip, hF]
  rw [hF] at hf'
  exact fourierIntegral_fourierIntegral_selfDualMeasure
    (nondegenerate_restrictScalars_compr₂_trace hB) hf hf' hx

/-- **Uniqueness of the complex self-dual measure**, as in `eq_selfDualMeasure`. -/
theorem eq_complexSelfDualMeasure [CompleteSpace E] {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ}
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → E} (hf : Integrable f μ)
    (hf' : Integrable (VectorFourier.fourierIntegral complexTraceChar μ B f) μ) {x : V}
    (hx : ContinuousAt f (-x)) (hfx : f (-x) ≠ 0)
    (h : VectorFourier.fourierIntegral complexTraceChar μ B.flip
      (VectorFourier.fourierIntegral complexTraceChar μ B f) x = f (-x)) :
    μ = complexSelfDualMeasure B := by
  have hF : VectorFourier.fourierIntegral complexTraceChar μ B f =
      VectorFourier.fourierIntegral 𝐞 μ ((B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ)) f :=
    funext (fourierIntegral_complexTraceChar_eq _ B f)
  have hflip : (B.flip.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ) =
      LinearMap.BilinForm.flip ((B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ)) := by
    ext
    simp
  rw [fourierIntegral_complexTraceChar_eq, hflip, hF] at h
  rw [hF] at hf'
  exact eq_selfDualMeasure (nondegenerate_restrictScalars_compr₂_trace hB) μ hf hf' hx hfx h

omit [BorelSpace V] in
/-- **Changing a complex pairing by `A`**: the complex self-dual measure of `(x, y) ↦ B (A x) y`
is `|det A|_ℂ ^ (1 / 2) = |det A|` times that of `B`, where `|z|_ℂ = |z| ^ 2` is the normalized
absolute value of `ℂ`. -/
theorem complexSelfDualMeasure_comp (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (A : V →ₗ[ℂ] V) :
    complexSelfDualMeasure (B ∘ₗ A) =
      ((‖LinearMap.det A‖₊ : ℝ≥0) : ℝ≥0∞) • complexSelfDualMeasure B := by
  have h : ((B ∘ₗ A).restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ) =
      LinearMap.BilinForm.compLeft ((B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ))
        (LinearMap.restrictScalars ℝ A) := by
    ext
    simp [compLeft_apply]
  rw [complexSelfDualMeasure, h, selfDualMeasure_compLeft, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply, complexSelfDualMeasure]
  congr 3
  rw [Complex.normSq_eq_norm_sq, ← NNReal.coe_inj, Real.coe_sqrt, coe_nnNorm, coe_nnNorm,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_sq (norm_nonneg _)]

omit [BorelSpace V] in
/-- **Rescaling a complex pairing by `a`** rescales the complex self-dual measure by
`|a|_ℂ ^ (dim V / 2) = |a| ^ dim V`. -/
theorem complexSelfDualMeasure_smul (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (a : ℂ) :
    complexSelfDualMeasure (a • B) =
      ((‖a‖₊ ^ Module.finrank ℂ V : ℝ≥0) : ℝ≥0∞) • complexSelfDualMeasure B := by
  have h : a • B = B ∘ₗ (a • LinearMap.id) := by
    ext
    simp
  rw [h, complexSelfDualMeasure_comp, LinearMap.det_smul, LinearMap.det_id, mul_one, nnNorm_pow]

/-- **Twice Lebesgue measure on `ℂ` is the self-dual measure of `(z, w) ↦ z w`** for `ψ_ℂ`. -/
theorem complexSelfDualMeasure_mul :
    complexSelfDualMeasure (LinearMap.mul ℂ ℂ) = (2 : ℝ≥0∞) • volume := by
  have hB : (LinearMap.mul ℂ ℂ).Nondegenerate :=
    ⟨fun x hx ↦ by simpa using hx 1, fun y hy ↦ by simpa using hy 1⟩
  have := Measure.IsAddHaarMeasure.smul (volume : Measure ℂ) (c := 2) (by simp) (by simp)
  set g : ℂ → ℂ := fun z ↦ Complex.exp (-(2 * π) * ‖z‖ ^ 2)
  have hF : VectorFourier.fourierIntegral complexTraceChar ((2 : ℝ≥0∞) • volume)
      (LinearMap.mul ℂ ℂ) g = g :=
    funext fun w ↦ fourierIntegral_complexTraceChar_gaussian w
  have hg : Integrable g ((2 : ℝ≥0∞) • volume) := by
    refine Integrable.smul_measure ?_ (by simp)
    have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := ((2 * π : ℝ) : ℂ)) (by simp [Real.pi_pos]) 0 (0 : ℂ)
    simpa [g, neg_mul] using this
  have hflip : (LinearMap.mul ℂ ℂ).flip = LinearMap.mul ℂ ℂ :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp
  refine (eq_complexSelfDualMeasure hB _ hg (by rw [hF]; exact hg) (x := 0) (by fun_prop)
    (by simp [g]) ?_).symm
  rw [hflip, hF, hF, neg_zero]

end TauCeti
