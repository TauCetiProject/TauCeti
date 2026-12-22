/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Disintegration.Sum
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Basic

/-!
# Skew-adjoint indices and fiber-convolution symmetry at a place

At a place `A` (`TauCeti.HermitianPlace`), the additive homomorphism
`TauCeti.HermitianPlace.quadricIndex` sends `r : A` to the skew-adjoint element
`τ δ r - star (τ δ r)`. On self-adjoint elements it multiplies by `δ`, so it is a left inverse to
the skew-to-self-adjoint map `β ↦ δ⁻¹ β`. Composing a disintegration integral identity along an
`A`-valued map with `quadricIndex` recasts it in skew-adjoint coordinates
(`TauCeti.HermitianPlace.lintegral_quadricIndex`), and combining two such identities yields
fiber-convolution symmetry (`TauCeti.HermitianPlace.lintegral_lintegral_quadricIndex_comm`).

## Main definitions and results

* `TauCeti.HermitianPlace.quadricIndex`: the additive homomorphism `A →+ skewAdjoint A` given by
  `r ↦ τ δ r - star (τ δ r)`, with `coe_quadricIndex`, `coe_quadricIndex_of_isSelfAdjoint`, and
  `quadricIndex_δ_inv_mul`, and `δ_inv_mul_coe_quadricIndex_of_isSelfAdjoint` for the converse on
  self-adjoint elements.
* `TauCeti.HermitianPlace.lintegral_quadricIndex`: recasting a disintegration integral formula
  along an `A`-valued map into skew-adjoint coordinates.
* `TauCeti.HermitianPlace.lintegral_lintegral_quadricIndex_comm`: fiber-convolution symmetry for
  s-finite kernels disintegrating measures along `A`-valued maps at a place.

## Provenance

Adapted from `New.Floors.Place.quadricIndex`,
`New.Floors.Place.IsDisintegration.lintegral_quadricIndex`, and
`New.Floors.Place.IsDisintegration.lintegral_lintegral_comm` in
`grh/src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A)

/-! ### Skew-adjoint index of a hermitian value -/

/-- The additive homomorphism `r ↦ τ δ r - star (τ δ r)` from `A` into `skewAdjoint A` at a
place `P`. When `r` is self-adjoint, its underlying element is `δ * r`
(`TauCeti.HermitianPlace.coe_quadricIndex_of_isSelfAdjoint`). -/
def quadricIndex : A →+ skewAdjoint A :=
  let f := AddMonoidHom.mulLeft (P.τ * P.δ)
  (f - (starAddEquiv : A ≃+ A).toAddMonoidHom.comp f).codRestrict (skewAdjoint A) fun r ↦ by
    rw [skewAdjoint.mem_iff]
    simp [star_sub, neg_sub]

/-- Unfolding the underlying value of `TauCeti.HermitianPlace.quadricIndex`. -/
theorem coe_quadricIndex (r : A) :
    (P.quadricIndex r : A) = P.τ * P.δ * r - star (P.τ * P.δ * r) :=
  (rfl)

/-- For a self-adjoint `r`, the underlying element of `P.quadricIndex r` is `δ * r`. -/
theorem coe_quadricIndex_of_isSelfAdjoint {r : A} (hr : IsSelfAdjoint r) :
    (P.quadricIndex r : A) = P.δ * r := by
  rw [coe_quadricIndex, star_mul, star_mul, P.star_δ, hr.star_eq]
  linear_combination (P.δ : A) * r * P.τ_add_star

/-- `P.quadricIndex` is a left inverse to `β ↦ δ⁻¹ * β` on skew-adjoint elements. -/
@[simp]
theorem quadricIndex_δ_inv_mul (β : skewAdjoint A) :
    P.quadricIndex (↑P.δ⁻¹ * (β : A)) = β := by
  ext
  have h : IsSelfAdjoint (↑P.δ⁻¹ * (β : A)) :=
    isSelfAdjoint_smul_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr P.star_δ_inv) β.property
  rw [P.coe_quadricIndex_of_isSelfAdjoint h, Units.mul_inv_cancel_left]

/-- For a self-adjoint `r`, multiplication by `δ⁻¹` recovers `r` from its index: `P.quadricIndex` is
injective on self-adjoint elements, with left inverse `β ↦ δ⁻¹ * β`. -/
theorem δ_inv_mul_coe_quadricIndex_of_isSelfAdjoint {r : A} (hr : IsSelfAdjoint r) :
    ↑P.δ⁻¹ * (P.quadricIndex r : A) = r := by
  rw [P.coe_quadricIndex_of_isSelfAdjoint hr, Units.inv_mul_cancel_left]

/-- `TauCeti.HermitianPlace.quadricIndex` is continuous. -/
@[fun_prop]
theorem continuous_quadricIndex [ContinuousStar A] : Continuous P.quadricIndex := by
  rw [continuous_induced_rng]
  have h :
      ((↑) : skewAdjoint A → A) ∘ P.quadricIndex = fun r ↦ P.τ * P.δ * r - star (P.τ * P.δ * r) :=
    funext P.coe_quadricIndex
  rw [h]
  fun_prop

/-- `TauCeti.HermitianPlace.quadricIndex` is measurable. -/
@[fun_prop]
theorem measurable_quadricIndex [ContinuousStar A] [BorelSpace A] : Measurable P.quadricIndex :=
  P.continuous_quadricIndex.measurable

/-! ### Disintegration in skew-adjoint coordinates and symmetry -/

/-- Rewriting a disintegration integral formula along an `A`-valued map `q : X → A` into
skew-adjoint coordinates via `TauCeti.HermitianPlace.quadricIndex`. -/
theorem lintegral_quadricIndex [ContinuousStar A] [BorelSpace A] {X : Type*} [MeasurableSpace X]
    {q : X → A} {μ : Measure X} {l : skewAdjoint A → Measure X}
    (hl : ∀ f : A × X → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (q x, x) ∂μ = ∫⁻ β, ∫⁻ x, f (↑P.δ⁻¹ * β, x) ∂l β ∂P.ν)
    {G : skewAdjoint A × X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (P.quadricIndex (q x), x) ∂μ = ∫⁻ β, ∫⁻ x, G (β, x) ∂l β ∂P.ν := by
  simpa only [P.quadricIndex_δ_inv_mul] using
    hl (fun p ↦ G (P.quadricIndex p.1, p.2))
      (hG.comp (P.measurable_quadricIndex.prodMap measurable_id))

/-- **Fiber-convolution symmetry at a place**: if s-finite kernels `l` and `l'` satisfy the
disintegration integral formulas for `μ` along `q : X → A` and `μ'` along `q' : Y → A`, then for
every skew-adjoint `β` and every measurable `f : X × Y → ℝ≥0∞`, integrating `f (y, z)` against
`l' (β - P.quadricIndex (q y))` and then `μ` equals integrating `f (y, z)` against
`l (β - P.quadricIndex (q' z))` and then `μ'`. -/
theorem lintegral_lintegral_quadricIndex_comm [ContinuousStar A] [BorelSpace A]
    [P.ν.IsNegInvariant] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {q : X → A} {q' : Y → A} {μ : Measure X} {μ' : Measure Y}
    {l : Kernel (skewAdjoint A) X} {l' : Kernel (skewAdjoint A) Y}
    [IsSFiniteKernel l] [IsSFiniteKernel l']
    (hl : ∀ f : A × X → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (q x, x) ∂μ = ∫⁻ β, ∫⁻ x, f (↑P.δ⁻¹ * β, x) ∂l β ∂P.ν)
    (hl' : ∀ f : A × Y → ℝ≥0∞, Measurable f →
      ∫⁻ y, f (q' y, y) ∂μ' = ∫⁻ β, ∫⁻ y, f (↑P.δ⁻¹ * β, y) ∂l' β ∂P.ν)
    (β : skewAdjoint A) {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, ∫⁻ z, f (y, z) ∂l' (β - P.quadricIndex (q y)) ∂μ =
      ∫⁻ z, ∫⁻ y, f (y, z) ∂l (β - P.quadricIndex (q' z)) ∂μ' :=
  TauCeti.lintegral_lintegral_sub_comm (fun _ hF ↦ P.lintegral_quadricIndex hl hF)
    (fun _ hF ↦ P.lintegral_quadricIndex hl' hF) β hf

end TauCeti.HermitianPlace
