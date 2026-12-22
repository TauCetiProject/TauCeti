/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pairing.PartialFourier
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite.Pi

import TauCeti.Analysis.Distribution.SchwartzSpace.Slice

/-!
# The partial Fourier transform on `(ℝ^{r₁} × ℂ^{r₂})^(ι ⊕ κ)`

Let `K` be a number field and `ι`, `κ` finite types. Read `(ℝ^{r₁} × ℂ^{r₂})^(ι ⊕ κ)` as
`(ℝ^{r₁} × ℂ^{r₂})^ι × (ℝ^{r₁} × ℂ^{r₂})^κ` through `ContinuousLinearEquiv.sumPiEquivProdPi`,
writing `Sum.elim u v` for the point with coordinates `u` on `ι` and `v` on `κ`. This file defines
the partial transform in the `κ` coordinates for the trace pairing (`mixedPiPartialFourier`):
`LinearMap.BilinForm.schwartzPartialFourierSnd` for `mixedPiTraceForm K κ`, whose self-dual
measure is the product of the images of the measures `μ_∞`
(`pi_map_infiniteAdeleHaar_eq_selfDualMeasure`). At `(u, v)` it is the transform `mixedPiFourier`
of the fibre `w ↦ φ (u, w)` (`mixedPiSliceRight`) at `v`.

## Main definitions

* `TauCeti.GlobalNumberFields.mixedPiSliceRight`: the fibre `w ↦ φ (u, w)` of a Schwartz function
  on `(ℝ^{r₁} × ℂ^{r₂})^(ι ⊕ κ)`, as a Schwartz function on `(ℝ^{r₁} × ℂ^{r₂})^κ`.
* `TauCeti.GlobalNumberFields.mixedPiPartialFourier`: the partial transform in the `κ`
  coordinates.

## Main results

* `TauCeti.GlobalNumberFields.mixedPiPartialFourier_sumElim`: the partial transform as an
  integral.
* `TauCeti.GlobalNumberFields.mixedPiPartialFourier_sumElim_eq_mixedPiFourier`: the fibres of the
  partial transform are the transforms of the fibres.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
-/

public section
noncomputable section

open MeasureTheory NumberField NumberField.mixedEmbedding SchwartzMap
  TauCeti.NumberField.mixedEmbedding

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

local notation "eSum" => ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ fun _ ↦ mixedSpace K

omit [NumberField K] [Fintype ι] [Fintype κ] in
/-- The inverse of `ContinuousLinearEquiv.sumPiEquivProdPi` is `Sum.elim`. Mathlib's inverse is
`Sum.rec`, which is `Sum.elim` by definition. -/
private theorem sumPiEquivProdPi_symm_apply (u : ι → mixedSpace K) (v : κ → mixedSpace K) :
    (eSum).symm (u, v) = Sum.elim u v :=
  (rfl)

omit [NumberField K] [Fintype ι] [Fintype κ] in
private theorem sumPiEquivProdPi_sumElim (u : ι → mixedSpace K) (v : κ → mixedSpace K) :
    eSum (Sum.elim u v) = (u, v) := by
  rw [← sumPiEquivProdPi_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

open scoped Classical in
variable (K ι κ) in
/-- **The fibre through `u`** of a Schwartz function on `(ℝ^{r₁} × ℂ^{r₂})^(ι ⊕ κ)`: the Schwartz
function `w ↦ φ (Sum.elim u w)` on `(ℝ^{r₁} × ℂ^{r₂})^κ`. -/
def mixedPiSliceRight (u : ι → mixedSpace K) :
    𝓢(ι ⊕ κ → mixedSpace K, ℂ) →L[ℂ] 𝓢(κ → mixedSpace K, ℂ) :=
  sliceRightCLM ℂ u ∘L compCLMOfContinuousLinearEquiv ℂ (eSum).symm

open scoped Classical in
@[simp]
theorem mixedPiSliceRight_apply (u : ι → mixedSpace K) (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (w : κ → mixedSpace K) :
    mixedPiSliceRight K ι κ u φ w = φ (Sum.elim u w) := by
  rw [mixedPiSliceRight, ContinuousLinearMap.comp_apply, sliceRightCLM_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, sumPiEquivProdPi_symm_apply]

open scoped Classical in
variable (K ι κ) in
/-- **The archimedean partial transform in the `κ` coordinates**:
`LinearMap.BilinForm.schwartzPartialFourierSnd` for the trace pairing `mixedPiTraceForm K κ`, read
on `(ℝ^{r₁} × ℂ^{r₂})^(ι ⊕ κ)` through `ContinuousLinearEquiv.sumPiEquivProdPi`. At `(u, v)` it is
the transform `mixedPiFourier K κ` of the fibre `w ↦ φ (u, w)` at `v`
(`mixedPiPartialFourier_sumElim_eq_mixedPiFourier`). -/
def mixedPiPartialFourier : 𝓢(ι ⊕ κ → mixedSpace K, ℂ) →L[ℂ] 𝓢(ι ⊕ κ → mixedSpace K, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ eSum ∘L (mixedPiTraceForm K κ).schwartzPartialFourierSnd ∘L
    compCLMOfContinuousLinearEquiv ℂ (eSum).symm

open scoped Classical in
/-- **`mixedPiPartialFourier` as an integral**: at `(u, v)` it is
`∫ 𝐞 (∑ₖ ⟪wₖ, T vₖ⟫) φ (u, w) dw` for `T = traceToEuclidean K` and `dw` the product of the images
of the measures `μ_∞` on the mixed space, as `mixedPiFourier_apply` is for `mixedPiFourier`. -/
theorem mixedPiPartialFourier_sumElim (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (u : ι → mixedSpace K) (v : κ → mixedSpace K) :
    mixedPiPartialFourier K ι κ φ (Sum.elim u v) =
      ∫ w, Real.fourierChar (∑ k, mixedInner K (w k) (traceToEuclidean K (v k))) •
        φ (Sum.elim u w) ∂Measure.pi fun _ : κ ↦ (infiniteAdeleHaar K).map eMixed := by
  rw [mixedPiPartialFourier, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, sumPiEquivProdPi_sumElim,
    LinearMap.BilinForm.coe_schwartzPartialFourierSnd, LinearMap.BilinForm.partialFourierSnd_apply,
    ← pi_map_infiniteAdeleHaar_eq_selfDualMeasure]
  simp only [VectorFourier.fourierIntegral, mixedPiTraceForm_apply, neg_neg,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, sumPiEquivProdPi_symm_apply]

open scoped Classical in
/-- **The fibres of the partial transform are the transforms of the fibres**: at `(u, v)` the
partial transform is `mixedPiFourier K κ` of the fibre through `u`, at `v`. -/
theorem mixedPiPartialFourier_sumElim_eq_mixedPiFourier (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (u : ι → mixedSpace K) (v : κ → mixedSpace K) :
    mixedPiPartialFourier K ι κ φ (Sum.elim u v) =
      mixedPiFourier K κ (mixedPiSliceRight K ι κ u φ) v := by
  simp only [mixedPiFourier_apply, mixedPiPartialFourier_sumElim, mixedPiSliceRight_apply]

end TauCeti.GlobalNumberFields
