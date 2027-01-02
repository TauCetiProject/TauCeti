/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# The product of data on finite parts

Let `E` be a CM field with Weil data `(j, α, υ)`, and let a bijection `e : n₁ ⊕ n₂ ≃ n` with
`s ∘ e = s₁ ⊔ s₂` split `𝔸^n` as `𝔸^{n₁} × 𝔸^{n₂}`. The product of data
`TauCeti.WeilData.boxProd` then induces the linear map
`TauCeti.WeilData.finitePartBoxProd : 𝒮_f(V₁) ⊗ 𝒮_f(V₂) → 𝒮(V)` on the tensor product of the
finite parts `TauCeti.WeilData.finitePart` (the spans of the finite Heisenberg translates of the
vacua). This file shows that `finitePartBoxProd` is injective with range exactly `𝒮_f(V)`, so it is
a linear equivalence `TauCeti.WeilData.finitePartBoxProdEquiv : 𝒮_f(V₁) ⊗ 𝒮_f(V₂) ≃ₗ 𝒮_f(V)`. In
particular a product of two finite data is finite
(`TauCeti.WeilData.boxProd_mem_finitePart`).

The proof is a short span computation: both the range and `𝒮_f(V)` are spans, and because
`ϱ_f(z₁) vac ⊠ ϱ_f(z₂) vac = ϱ_f(z) vac` with `z` the vector with parts `z₁` and `z₂`
(`TauCeti.WeilData.boxProd_finHeisenbergOp` and `TauCeti.WeilData.boxProd_dataVacuum`), the
generators match once `e` is used to split a vector into its two parts. Injectivity comes from
`TauCeti.WeilData.lift_boxProd_injective` together with the injectivity of the inclusion of the
tensor product of the finite parts, which holds as `ℂ`-vector spaces are flat.

## Main definitions

* `TauCeti.WeilData.finitePartBoxProd`: the map `𝒮_f(V₁) ⊗ 𝒮_f(V₂) → 𝒮(V)` induced by the product
  of data.
* `TauCeti.WeilData.finitePartBoxProdEquiv`: the induced linear equivalence
  `𝒮_f(V₁) ⊗ 𝒮_f(V₂) ≃ₗ 𝒮_f(V)`.

## Main results

* `TauCeti.WeilData.boxProd_mem_finitePart`: the product of two finite data is finite.
* `TauCeti.WeilData.finitePartBoxProd_injective`, `TauCeti.WeilData.range_finitePartBoxProd`: the
  induced map on finite parts is injective with range the finite part of the target.

## Attribution

Adapted from `New.Seesaw.arrowTensor`, `New.Seesaw.injective_arrowTensor`,
`New.Seesaw.leftInverse_arrowTensor` and `New.Seesaw.range_arrowTensor` in
`src/Lib/Weil/DualPair/TwoEdges.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, revision bc0e48a9c6, Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There
`arrowTensor` is the composite of the flip of a dual pair with the product of data on the
`Hom`-spaces of two consecutive theta lifts, whose range is the finite part of `Hom(V', V⁻ ⊕ V'')`
and whose left inverse evaluates a datum of that finite part. Here the construction is at the level
of a general splitting `e` of the signs, without the flip or the `Hom`-spaces.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open MeasureTheory Matrix
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing ComplexConjugate TensorProduct

namespace TauCeti

variable {E : Type*} [Field E] {n n₁ n₂ : Type*} {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

variable {e : n₁ ⊕ n₂ ≃ n} [NumberField E]

namespace WeilData

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
variable [Fintype n] [Fintype n₁] [Fintype n₂] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]
variable (hs : s ∘ e = Sum.elim s₁ s₂)

/-- A product of finite Heisenberg translates of the vacua is a finite Heisenberg translate of the
vacuum: `ϱ_f(z₁) vac ⊠ ϱ_f(z₂) vac = ϱ_f(z) vac`, where `z` is the vector with parts `z₁` and
`z₂`. -/
theorem boxProd_finHeisenbergOp_dataVacuum (z₁ : n₁ → 𝔸ᶠ[E]) (z₂ : n₂ → 𝔸ᶠ[E]) :
    W.boxProd hs (W.finHeisenbergOp s₁ z₁ (W.dataVacuum s₁))
        (W.finHeisenbergOp s₂ z₂ (W.dataVacuum s₂)) =
      W.finHeisenbergOp s (Sum.elim z₁ z₂ ∘ e.symm) (W.dataVacuum s) := by
  rw [boxProd_finHeisenbergOp, boxProd_dataVacuum]

/-- The map `𝒮_f(V₁) ⊗ 𝒮_f(V₂) → 𝒮(V)` induced by the product of data `⊠` on the tensor product of
the finite parts. -/
def finitePartBoxProd : (W.finitePart s₁) ⊗[ℂ] (W.finitePart s₂) →ₗ[ℂ] W.spaceOfData s :=
  TensorProduct.lift (W.boxProd hs).toLinearMap₁₂ ∘ₗ
    TensorProduct.mapIncl (W.finitePart s₁) (W.finitePart s₂)

@[simp]
theorem finitePartBoxProd_tmul (f₁ : W.finitePart s₁) (f₂ : W.finitePart s₂) :
    W.finitePartBoxProd hs (f₁ ⊗ₜ f₂) = W.boxProd hs f₁ f₂ := by
  simp [finitePartBoxProd, TensorProduct.mapIncl]

/-- The range of `TauCeti.WeilData.finitePartBoxProd` is exactly the finite part `𝒮_f(V)` of the
target. Both sides are spans, and the product of two generators `ϱ_f(z₁) vac`, `ϱ_f(z₂) vac` is the
generator `ϱ_f(z) vac` with `z` the vector with the two parts; every `z` arises this way. -/
theorem range_finitePartBoxProd :
    LinearMap.range (W.finitePartBoxProd hs) = W.finitePart s := by
  rw [finitePartBoxProd, ← TensorProduct.map₂_eq_range_lift_comp_mapIncl]
  simp only [finitePart_def, Submodule.map₂_span_span]
  congr 1
  ext f
  constructor
  · rintro ⟨-, ⟨z₁, rfl⟩, -, ⟨z₂, rfl⟩, rfl⟩
    exact ⟨Sum.elim z₁ z₂ ∘ e.symm, (W.boxProd_finHeisenbergOp_dataVacuum hs z₁ z₂).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨_, ⟨z ∘ e ∘ Sum.inl, rfl⟩, _, ⟨z ∘ e ∘ Sum.inr, rfl⟩, ?_⟩
    have h : Sum.elim (z ∘ e ∘ Sum.inl) (z ∘ e ∘ Sum.inr) ∘ e.symm = z := by
      rw [← Function.comp_assoc, ← Function.comp_assoc, Sum.elim_comp_inl_inr,
        Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    have key := W.boxProd_finHeisenbergOp_dataVacuum hs (z ∘ e ∘ Sum.inl) (z ∘ e ∘ Sum.inr)
    rw [h] at key
    exact key

/-- The product of two finite data is finite: `f₁ ⊠ f₂ ∈ 𝒮_f(V)` when `f₁ ∈ 𝒮_f(V₁)` and
`f₂ ∈ 𝒮_f(V₂)`. -/
theorem boxProd_mem_finitePart {f₁ : W.spaceOfData s₁} {f₂ : W.spaceOfData s₂}
    (h₁ : f₁ ∈ W.finitePart s₁) (h₂ : f₂ ∈ W.finitePart s₂) :
    W.boxProd hs f₁ f₂ ∈ W.finitePart s := by
  rw [← W.range_finitePartBoxProd hs]
  exact ⟨⟨f₁, h₁⟩ ⊗ₜ ⟨f₂, h₂⟩, W.finitePartBoxProd_tmul hs _ _⟩

/-- The map `TauCeti.WeilData.finitePartBoxProd` on the tensor product of the finite parts is
injective: the full product map `𝒮(V₁) ⊗ 𝒮(V₂) → 𝒮(V)` is injective
(`TauCeti.WeilData.lift_boxProd_injective`), and the inclusion of the tensor product of the finite
parts is injective because `ℂ`-vector spaces are flat. -/
theorem finitePartBoxProd_injective : Function.Injective (W.finitePartBoxProd hs) := by
  rw [finitePartBoxProd, LinearMap.coe_comp]
  exact (W.lift_boxProd_injective hs).comp
    (TensorProduct.map_injective_of_flat_flat _ _ (W.finitePart s₁).injective_subtype
      (W.finitePart s₂).injective_subtype)

/-- The product of data induces a linear equivalence `𝒮_f(V₁) ⊗ 𝒮_f(V₂) ≃ₗ 𝒮_f(V)` between the
tensor product of the finite parts and the finite part of the target. -/
def finitePartBoxProdEquiv :
    (W.finitePart s₁) ⊗[ℂ] (W.finitePart s₂) ≃ₗ[ℂ] W.finitePart s :=
  (LinearEquiv.ofInjective _ (W.finitePartBoxProd_injective hs)).trans
    (LinearEquiv.ofEq _ _ (W.range_finitePartBoxProd hs))

@[simp]
theorem finitePartBoxProdEquiv_tmul (f₁ : W.finitePart s₁) (f₂ : W.finitePart s₂) :
    (W.finitePartBoxProdEquiv hs (f₁ ⊗ₜ f₂) : W.spaceOfData s) = W.boxProd hs f₁ f₂ := by
  rw [show ((W.finitePartBoxProdEquiv hs (f₁ ⊗ₜ f₂) : W.finitePart s) : W.spaceOfData s) =
      W.finitePartBoxProd hs (f₁ ⊗ₜ f₂) from rfl, finitePartBoxProd_tmul]

end WeilData

end TauCeti
