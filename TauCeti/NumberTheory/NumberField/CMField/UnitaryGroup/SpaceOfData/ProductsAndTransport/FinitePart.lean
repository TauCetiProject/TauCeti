/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RingHomIsometric
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport

/-!
# Products and transport on the finite parts of the spaces of data

Let `E` be a CM field with Weil data. The finite part `𝒮_f(V)` of the space of data `𝒮(V)` is the
span of the translates `ϱ_f(z) vac` of the vacuum by finite vectors
(`TauCeti.WeilData.finitePart`). This file describes how it behaves under the two constructions of
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport`.

**Products.** Let `e : n₁ ⊕ n₂ ≃ n` split the signs `s` into `s₁` and `s₂`. The map
`𝒮(V₁) ⊗ 𝒮(V₂) → 𝒮(V)` induced by the product of data `f₁ ⊠ f₂` is injective
(`TauCeti.WeilData.lift_boxProd_injective`). As
`ϱ_f(z₁) vac ⊠ ϱ_f(z₂) vac = ϱ_f(z) vac` for the vector `z` with parts `z₁` and `z₂`, it maps
`𝒮_f(V₁) ⊗ 𝒮_f(V₂)` onto `𝒮_f(V)`. This gives an isomorphism
`𝒮_f(V₁) ⊗ 𝒮_f(V₂) ≃ 𝒮_f(V)`.

**Transport.** A change of coordinates `φ` with finite part `B` carries `ϱ_f(B z) vac` to a multiple
of `ϱ_f(z) vac` by a unit scalar, so the transport of data `D_φ` maps the finite part onto the
finite part.

## Main definitions

* `TauCeti.WeilData.finitePartTensorEquiv`: the isomorphism `𝒮_f(V₁) ⊗ 𝒮_f(V₂) ≃ 𝒮_f(V)`,
  `f₁ ⊗ f₂ ↦ f₁ ⊠ f₂`.
* `TauCeti.WeilData.CoordChange.finitePartEquiv`: the isomorphism `𝒮_f(V₁) ≃ 𝒮_f(V)` induced by a
  change of coordinates, semilinear along its ring homomorphism `σ` of `ℂ`.

## Main results

* `TauCeti.WeilData.map₂_boxProd_finitePart`, `TauCeti.WeilData.boxProd_mem_finitePart`: products of
  elements of the finite parts span the finite part.
* `TauCeti.WeilData.CoordChange.map_finitePart`,
  `TauCeti.WeilData.CoordChange.map_mem_finitePart_iff`: the transport of data preserves the finite
  part.

## Attribution

Adapted from `New.Seesaw.arrowTensor` and `New.Seesaw.range_arrowTensor` in
`src/Lib/Weil/DualPair/TwoEdges.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
at `bc0e48a9c6` (Apache 2.0), which descends from https://github.com/lsernau/grh-lean
(Copyright 2026 Anthropic, PBC). There the statements are about the composite of the flip of a dual
pair with a product of data; here they are proved separately for any product and any change of
coordinates.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField TensorProduct
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n₁ n₂ : Type*}

variable [Fintype n] [Fintype n₁] [Fintype n₂] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

section Product

variable {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = Sum.elim s₁ s₂)

/-- **The finite part of a product**: the products of elements of `𝒮_f(V₁)` and `𝒮_f(V₂)` span
`𝒮_f(V)`. -/
theorem map₂_boxProd_finitePart :
    Submodule.map₂ (W.boxProd hs).toLinearMap₁₂ (W.finitePart s₁) (W.finitePart s₂) =
      W.finitePart s := by
  rw [finitePart_def, finitePart_def, finitePart_def, Submodule.map₂_span_span,
    Set.image2_range]
  -- `ϱ_f(z₁) vac ⊠ ϱ_f(z₂) vac = ϱ_f(z) vac`, and every `z` has parts `z₁`, `z₂`.
  have h (z₁ : n₁ → 𝔸ᶠ[E]) (z₂ : n₂ → 𝔸ᶠ[E]) :
      W.boxProd hs (W.finHeisenbergOp s₁ z₁ (W.dataVacuum s₁))
          (W.finHeisenbergOp s₂ z₂ (W.dataVacuum s₂)) =
        W.finHeisenbergOp s (Sum.elim z₁ z₂ ∘ e.symm) (W.dataVacuum s) := by
    rw [boxProd_finHeisenbergOp, boxProd_dataVacuum]
  congr 1
  ext f
  constructor
  · rintro ⟨⟨z₁, z₂⟩, rfl⟩
    exact ⟨_, (h z₁ z₂).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨(z ∘ e ∘ Sum.inl, z ∘ e ∘ Sum.inr), (h _ _).trans ?_⟩
    have hz : Sum.elim (z ∘ e ∘ Sum.inl) (z ∘ e ∘ Sum.inr) ∘ e.symm = z := by
      ext i
      obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp
    rw [hz]

/-- A product of elements of the finite parts is in the finite part. -/
theorem boxProd_mem_finitePart {f₁ : W.spaceOfData s₁} {f₂ : W.spaceOfData s₂}
    (hf₁ : f₁ ∈ W.finitePart s₁) (hf₂ : f₂ ∈ W.finitePart s₂) :
    W.boxProd hs f₁ f₂ ∈ W.finitePart s := by
  rw [← W.map₂_boxProd_finitePart hs]
  exact Submodule.apply_mem_map₂ _ hf₁ hf₂

/-- **The finite part of a product is the tensor product of the finite parts**: the isomorphism
`𝒮_f(V₁) ⊗ 𝒮_f(V₂) ≃ 𝒮_f(V)` with `f₁ ⊗ f₂ ↦ f₁ ⊠ f₂`. -/
def finitePartTensorEquiv : W.finitePart s₁ ⊗[ℂ] W.finitePart s₂ ≃ₗ[ℂ] W.finitePart s :=
  LinearEquiv.ofBijective
    (((TensorProduct.lift (W.boxProd hs).toLinearMap₁₂) ∘ₗ
      TensorProduct.mapIncl (W.finitePart s₁) (W.finitePart s₂)).codRestrict (W.finitePart s)
      fun t ↦ by
        rw [← W.map₂_boxProd_finitePart hs, TensorProduct.map₂_eq_range_lift_comp_mapIncl]
        exact LinearMap.mem_range_self _ t) <| by
    constructor
    · refine (LinearMap.injective_codRestrict_iff _).2 ((W.lift_boxProd_injective hs).comp ?_)
      exact TensorProduct.map_injective_of_flat_flat _ _ (Submodule.subtype_injective _)
        (Submodule.subtype_injective _)
    · rintro ⟨f, hf⟩
      rw [← W.map₂_boxProd_finitePart hs, TensorProduct.map₂_eq_range_lift_comp_mapIncl] at hf
      obtain ⟨t, rfl⟩ := hf
      exact ⟨t, rfl⟩

/-- The isomorphism of the finite part of a product sends `f₁ ⊗ f₂` to `f₁ ⊠ f₂`. -/
@[simp]
theorem coe_finitePartTensorEquiv_tmul (f₁ : W.finitePart s₁) (f₂ : W.finitePart s₂) :
    (W.finitePartTensorEquiv hs (f₁ ⊗ₜ f₂) : W.spaceOfData s) = W.boxProd hs f₁ f₂ :=
  (rfl)

end Product

section Transport

variable [DecidableEq (InfinitePlace E)] {W} {σ : ℂ →+* ℂ}

namespace CoordChange

variable (D : W.CoordChange s s₁ σ) [RingHomIsometric σ]

/-- **The transport of data preserves the finite part**: `D_φ` maps `𝒮_f(V₁)` onto `𝒮_f(V)`. -/
theorem map_finitePart :
    (W.finitePart s₁).map D.map.toLinearMap = W.finitePart s := by
  -- `D_φ(ϱ_f(B z) vac)` is a nonzero multiple of `ϱ_f(z) vac`, and `B` is onto.
  have h (z : n → 𝔸ᶠ[E]) : D.map (W.finHeisenbergOp s₁ (D.finEquiv z) (W.dataVacuum s₁)) =
      (((W.semichar z)⁻¹ : Circle) * σ (W.semichar (D.finEquiv z)) : ℂ) •
        W.finHeisenbergOp s z (W.dataVacuum s) := by
    rw [map_finHeisenbergOp, map_dataVacuum]
  rw [finitePart_def, finitePart_def, Submodule.map_span, ← Set.range_comp,
    ← D.finEquiv.surjective.range_comp]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    refine Set.range_subset_iff.2 fun z ↦ ?_
  · rw [Function.comp_apply, Function.comp_apply, ContinuousLinearMap.coe_coe, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)
  · refine (Submodule.smul_mem_iff _ (s := (((W.semichar z)⁻¹ : Circle) : ℂ) *
      σ (W.semichar (D.finEquiv z))) (by simp)).1 ?_
    rw [← h]
    exact Submodule.subset_span ⟨z, rfl⟩

/-- The transport `D_φ f` is in the finite part exactly when `f` is. -/
@[simp]
theorem map_mem_finitePart_iff {f : W.spaceOfData s₁} :
    D.map f ∈ W.finitePart s ↔ f ∈ W.finitePart s₁ := by
  rw [← D.map_finitePart]
  exact ⟨fun ⟨g, hg, h⟩ ↦ D.map_bijective.injective h ▸ hg, fun hf ↦ ⟨f, hf, rfl⟩⟩

/-- **The finite-part equivalence of a change of coordinates**: the `σ`-semilinear isomorphism
`𝒮_f(V₁) ≃ 𝒮_f(V)` induced by `D.map`. -/
def finitePartEquiv {σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] :
    W.finitePart s₁ ≃ₛₗ[σ] W.finitePart s :=
  (LinearEquiv.ofBijective D.map.toLinearMap D.map_bijective).ofSubmodules
    (W.finitePart s₁) (W.finitePart s) D.map_finitePart

/-- The finite-part equivalence of a change of coordinates acts as `D.map`. -/
@[simp]
theorem coe_finitePartEquiv_apply {σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (f : W.finitePart s₁) :
    (D.finitePartEquiv f : W.spaceOfData s) = D.map f :=
  (rfl)

end CoordChange

end Transport

end TauCeti.WeilData
