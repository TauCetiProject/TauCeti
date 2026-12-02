/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pairing.SelfDual
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MeasurePi
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# The Fourier transform on the infinite adeles of `K^ι`

Let `K` be a number field with infinite adeles `K_∞`, standard character `ψ_∞` and normalized Haar
measure `μ_∞` (`infiniteAdeleHaar`), and let `ι` be a finite type. Write
`e = InfiniteAdeleRing.continuousAddEquivMixedSpace K` for the identification of `K_∞` with the
mixed space `ℝ^{r₁} × ℂ^{r₂}`, applied in each coordinate of `K_∞^ι`.

This file extends the one-coordinate transform `mixedSchwartzFourier` of `Fourier.Infinite` to the
product `(ℝ^{r₁} × ℂ^{r₂})^ι`. The pairing is the orthogonal sum `B (u, v) = -∑ᵢ ⟪uᵢ, T vᵢ⟫`
(`mixedPiTraceForm`, built with `LinearMap.BilinForm.pi`), where `T = traceToEuclidean K`, so that
`ψ_∞ (-∑ᵢ xᵢ yᵢ) = 𝐞 (-B (e x, e y))` for `x y : K_∞^ι`. Its self-dual transform `mixedPiFourier`
is `LinearMap.BilinForm.fourierTransformCLM B`. The product of the images of `μ_∞` on
the mixed space is the self-dual measure of `B`
(`pi_map_infiniteAdeleHaar_eq_selfDualMeasure`), by uniqueness of the self-dual measure
(`LinearMap.BilinForm.eq_selfDualMeasure`) and inversion `mixedSchwartzFourier_mixedSchwartzFourier`
for products in the coordinates. So `mixedPiFourier` is an integral on `K_∞^ι` against the product
of the measures `μ_∞` (`integral_pi_infiniteAdeleHaar_eq_mixedPiFourier`).

## Main definitions

* `TauCeti.GlobalNumberFields.mixedPiTraceForm`: the trace pairing on `(ℝ^{r₁} × ℂ^{r₂})^ι`.
* `TauCeti.GlobalNumberFields.mixedPiFourier`: its self-dual transform on Schwartz space.

## Main results

* `TauCeti.GlobalNumberFields.mixedPiFourier_mixedPiFourier`: `𝓕 (𝓕 φ) (u) = φ (-u)`.
* `TauCeti.GlobalNumberFields.pi_map_infiniteAdeleHaar_eq_selfDualMeasure`,
  `TauCeti.GlobalNumberFields.mixedPiFourier_apply`: the product of the measures `μ_∞` on
  `(ℝ^{r₁} × ℂ^{r₂})^ι` is self-dual for the trace pairing, and `mixedPiFourier` is the integral
  against it.
* `TauCeti.GlobalNumberFields.integral_pi_infiniteAdeleHaar_eq_mixedPiFourier`: the same integral
  read on `K_∞^ι`.
* `TauCeti.GlobalNumberFields.integrable_comp_pi_continuousAddEquivMixedSpace`: Schwartz functions
  on `(ℝ^{r₁} × ℂ^{r₂})^ι`, read on `K_∞^ι`, are integrable for the product of the measures `μ_∞`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §§2.2, 4.1.
-/

public section
noncomputable section

open MeasureTheory NumberField NumberField.mixedEmbedding SchwartzMap
  TauCeti.NumberField.mixedEmbedding

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

open scoped Classical in
variable (K ι) in
/-- **The trace pairing on `(ℝ^{r₁} × ℂ^{r₂})^ι`**, with the sign of the standard character: the
orthogonal sum `B (u, v) = -∑ᵢ ⟪uᵢ, T vᵢ⟫` of the forms `-⟪·, T ·⟫` of the coordinates, where
`T = traceToEuclidean K`, so that `⟪u, T v⟫` is the trace of the product `u v`
(`infiniteAdeleTrace_mul`). With it, `ψ_∞ (-∑ᵢ xᵢ yᵢ) = 𝐞 (-B (e x, e y))` for `x y : K_∞^ι` and
`e = InfiniteAdeleRing.continuousAddEquivMixedSpace K` applied in each coordinate. -/
def mixedPiTraceForm : LinearMap.BilinForm ℝ (ι → mixedSpace K) :=
  LinearMap.BilinForm.pi fun _ ↦
    -(mixedInnerBilin K).compl₂ (traceToEuclidean K : mixedSpace K →ₗ[ℝ] mixedSpace K)

open scoped Classical in
@[simp]
theorem mixedPiTraceForm_apply (u v : ι → mixedSpace K) :
    mixedPiTraceForm K ι u v = -∑ i, mixedInner K (u i) (traceToEuclidean K (v i)) := by
  simp [mixedPiTraceForm, mixedInnerBilin_apply]

open scoped Classical in
/-- The trace pairing is symmetric. -/
theorem mixedPiTraceForm_isSymm : (mixedPiTraceForm K ι).IsSymm :=
  LinearMap.BilinForm.isSymm_pi_iff.2 fun _ ↦ ⟨fun u v ↦ by
    simp [mixedInnerBilin_apply, mixedInner_traceToEuclidean_comm u]⟩

open scoped Classical in
/-- The trace pairing is nondegenerate: in each coordinate, `-⟪u, T (T⁻¹ u)⟫ = -⟪u, u⟫`. -/
theorem mixedPiTraceForm_nondegenerate : (mixedPiTraceForm K ι).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_pi_iff.2 fun i ↦ ?_
  refine ((LinearMap.BilinForm.isSymm_pi_iff.1 (mixedPiTraceForm_isSymm (K := K) (ι := ι))
    i).isRefl.nondegenerate_iff_separatingLeft).2 fun u hu ↦ ?_
  have h : mixedInner K u u = 0 := by
    simpa [mixedInnerBilin_apply] using hu ((traceToEuclidean K).symm u)
  by_contra hu0
  exact (mixedInner_self_pos K hu0).ne' h

open scoped Classical in
variable (K ι) in
/-- **The archimedean transform in the coordinates**: the transform
`φ ↦ (v ↦ ∫ 𝐞 (-B (u, v)) φ u du)` of Schwartz functions on `(ℝ^{r₁} × ℂ^{r₂})^ι` for the trace
pairing `B = mixedPiTraceForm K ι` and its self-dual measure. That measure is the product of the
images of the measures `μ_∞` on the mixed space (`pi_map_infiniteAdeleHaar_eq_selfDualMeasure`),
so the transform is an integral on the mixed space (`mixedPiFourier_apply`) and on `K_∞^ι`
(`integral_pi_infiniteAdeleHaar_eq_mixedPiFourier`). -/
def mixedPiFourier : 𝓢(ι → mixedSpace K, ℂ) →L[ℂ] 𝓢(ι → mixedSpace K, ℂ) :=
  LinearMap.BilinForm.fourierTransformCLM (mixedPiTraceForm_nondegenerate (K := K) (ι := ι))

open scoped Classical in
/-- `mixedPiFourier` is the self-dual transform `LinearMap.BilinForm.fourierTransformCLM` of the
trace pairing. -/
theorem mixedPiFourier_def :
    mixedPiFourier K ι = LinearMap.BilinForm.fourierTransformCLM
      (mixedPiTraceForm_nondegenerate (K := K) (ι := ι)) := by
  rw [mixedPiFourier]

open scoped Classical in
/-- **Fourier inversion for `mixedPiFourier`**: `𝓕 (𝓕 φ) (u) = φ (-u)`, since the trace pairing
is symmetric. -/
theorem mixedPiFourier_mixedPiFourier (φ : 𝓢(ι → mixedSpace K, ℂ)) (u : ι → mixedSpace K) :
    mixedPiFourier K ι (mixedPiFourier K ι φ) u = φ (-u) :=
  LinearMap.BilinForm.fourierTransformCLM_fourierTransformCLM mixedPiTraceForm_nondegenerate
    (τ := id)
    (mixedPiTraceForm_isSymm (K := K) (ι := ι)).eq φ u

open scoped Classical in
private instance : ((infiniteAdeleHaar K).map eMixed).IsAddHaarMeasure :=
  ContinuousAddEquiv.isAddHaarMeasure_map _ _

open scoped Classical in
private theorem measurePreserving_mixedHaar :
    MeasurePreserving eMixed (infiniteAdeleHaar K) ((infiniteAdeleHaar K).map eMixed) :=
  ⟨(eMixed).continuous.measurable, rfl⟩

open scoped Classical in
private instance : (Measure.pi fun _ : ι ↦ (infiniteAdeleHaar K).map eMixed).IsAddHaarMeasure :=
  have : MeasurableAdd (mixedSpace K) := inferInstance
  Measure.pi.isAddHaarMeasure _

open scoped Classical in
/-- Reading `K_∞^ι` in the mixed space carries the product of the measures `μ_∞` to the product of
their images on the mixed space. -/
private theorem measurePreserving_pi_mixedHaar :
    MeasurePreserving (fun (x : ι → InfiniteAdeleRing K) i ↦ eMixed (x i))
      (Measure.pi fun _ : ι ↦ infiniteAdeleHaar K)
      (Measure.pi fun _ : ι ↦ (infiniteAdeleHaar K).map eMixed) :=
  measurePreserving_pi _ _ fun _ ↦ measurePreserving_mixedHaar

omit [Fintype ι] in
private theorem measurableEmbedding_pi_eMixed [Finite ι] :
    MeasurableEmbedding fun (x : ι → InfiniteAdeleRing K) i ↦ eMixed (x i) :=
  (Homeomorph.piCongrRight fun _ : ι ↦ (eMixed).toHomeomorph).measurableEmbedding

open scoped Classical in
/-- The transform for the trace pairing and the product measure of a product of Schwartz functions
in the coordinates is the product of the transforms `mixedSchwartzFourier`. -/
private theorem fourierIntegral_pi_mixedHaar_prod (φ : ι → 𝓢(mixedSpace K, ℂ))
    (v : ι → mixedSpace K) :
    VectorFourier.fourierIntegral Real.fourierChar
        (Measure.pi fun _ : ι ↦ (infiniteAdeleHaar K).map eMixed)
        (mixedPiTraceForm K ι) (fun u ↦ ∏ i, φ i (u i)) v =
      ∏ i, mixedSchwartzFourier K (φ i) (v i) := by
  simp only [VectorFourier.fourierIntegral, mixedPiTraceForm_apply, neg_neg,
    AddChar.map_sum_eq_prod, mixedSchwartzFourier_eq_integral]
  rw [← integral_fintype_prod_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Circle.coe_prod]

open scoped Classical in
/-- **The product of the measures `μ_∞` is self-dual for the trace pairing**: the product over `ι`
of the images of `μ_∞` on the mixed space is the self-dual measure of `mixedPiTraceForm K ι`, by
uniqueness of the self-dual measure and inversion for a product in the coordinates. -/
theorem pi_map_infiniteAdeleHaar_eq_selfDualMeasure :
    Measure.pi (fun _ : ι ↦ (infiniteAdeleHaar K).map eMixed) =
      (mixedPiTraceForm K ι).selfDualMeasure := by
  obtain ⟨φ, hφ⟩ := exists_apply_zero_ne_zero (mixedSpace K)
  have hflip : (mixedPiTraceForm K ι).flip = mixedPiTraceForm K ι :=
    LinearMap.BilinForm.isSymm_iff_flip.1 mixedPiTraceForm_isSymm
  have hF := funext (fourierIntegral_pi_mixedHaar_prod (K := K) (ι := ι) fun _ ↦ φ)
  refine LinearMap.BilinForm.eq_selfDualMeasure (mixedPiTraceForm_nondegenerate (K := K) (ι := ι))
    _ (f := fun u ↦ ∏ i, φ (u i)) (x := 0) (Integrable.fintype_prod fun _ ↦ φ.integrable) ?_
    (continuous_finsetProd _ fun i _ ↦ φ.continuous.comp (continuous_apply i)).continuousAt ?_ ?_
  · rw [hF]
    exact Integrable.fintype_prod fun _ ↦ (mixedSchwartzFourier K φ).integrable
  · simp only [neg_zero, Pi.zero_apply]
    exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ hφ
  · rw [hF, hflip, fourierIntegral_pi_mixedHaar_prod]
    simp [mixedSchwartzFourier_mixedSchwartzFourier]

open scoped Classical in
/-- **`mixedPiFourier` as an integral on the mixed space**:
`mixedPiFourier K ι φ v = ∫ 𝐞 (∑ᵢ ⟪uᵢ, T vᵢ⟫) φ u du` for `T = traceToEuclidean K` and `du` the
product of the images of `μ_∞` on the mixed space. -/
theorem mixedPiFourier_apply (φ : 𝓢(ι → mixedSpace K, ℂ)) (v : ι → mixedSpace K) :
    mixedPiFourier K ι φ v =
      ∫ u, Real.fourierChar (∑ i, mixedInner K (u i) (traceToEuclidean K (v i))) • φ u
        ∂Measure.pi fun _ : ι ↦ (infiniteAdeleHaar K).map eMixed := by
  rw [mixedPiFourier_def,
    LinearMap.BilinForm.coe_fourierTransformCLM (mixedPiTraceForm_nondegenerate (K := K) (ι := ι)),
    ← pi_map_infiniteAdeleHaar_eq_selfDualMeasure, VectorFourier.fourierIntegral]
  simp only [mixedPiTraceForm_apply, neg_neg]

open scoped Classical in
/-- **The transform on `K_∞^ι`**: for `φ` Schwartz on `(ℝ^{r₁} × ℂ^{r₂})^ι` and `y : K_∞^ι`, the
integral over `x : K_∞^ι` of `ψ_∞ (-∑ᵢ xᵢ yᵢ) φ (e x)` for the product of the measures `μ_∞` is
`mixedPiFourier K ι φ (e y)`, where `e = InfiniteAdeleRing.continuousAddEquivMixedSpace K` is
applied in each coordinate. -/
theorem integral_pi_infiniteAdeleHaar_eq_mixedPiFourier (φ : 𝓢(ι → mixedSpace K, ℂ))
    (y : ι → InfiniteAdeleRing K) :
    ∫ x, (∏ i, infiniteAdeleAddChar K (-(x i * y i))) • φ (fun i ↦ eMixed (x i))
        ∂Measure.pi (fun _ : ι ↦ infiniteAdeleHaar K) =
      mixedPiFourier K ι φ (fun i ↦ eMixed (y i)) := by
  rw [mixedPiFourier_apply,
    ← measurePreserving_pi_mixedHaar.integral_comp measurableEmbedding_pi_eMixed]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [infiniteAdeleAddChar_neg_mul, AddChar.map_sum_eq_prod]

open scoped Classical in
/-- A Schwartz function `φ` on `(ℝ^{r₁} × ℂ^{r₂})^ι`, read on `K_∞^ι` as `φ ∘ e` with
`e = InfiniteAdeleRing.continuousAddEquivMixedSpace K` in each coordinate, is integrable for the
product of the measures `μ_∞`. -/
theorem integrable_comp_pi_continuousAddEquivMixedSpace (φ : 𝓢(ι → mixedSpace K, ℂ)) :
    Integrable (fun a : ι → InfiniteAdeleRing K ↦ φ fun i ↦ eMixed (a i))
      (Measure.pi fun _ : ι ↦ infiniteAdeleHaar K) :=
  (measurePreserving_pi_mixedHaar.integrable_comp_emb measurableEmbedding_pi_eMixed).2
    φ.integrable

end TauCeti.GlobalNumberFields
