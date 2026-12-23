/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

/-!
# Rational vectors of an orthogonal sum

Let `V₁` and `V₂` be hermitian spaces with an adelic frame over a CM field `E`, and `V₁ ⊕ V₂`
their orthogonal sum (`TauCeti.FramedHermitianSpace.sum`). The frame of `V₁ ⊕ V₂` is block
diagonal, so the rational vectors of `V₁ ⊕ V₂` are those of `V₁` and of `V₂`, joined along the
splitting `𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^{n₁ ⊕ n₂}` (`TauCeti.adelicSplitEquiv`). More generally, the rational
vectors of `V` split along a bijection `e : n₁ ⊕ n₂ ≃ n` as soon as the frame of `V` is that of
`V₁ ⊕ V₂` reindexed along `e`; the Gram matrix of `V` plays no role.

## Main results

* `TauCeti.FramedHermitianSpace.rationalVectors_of_blocks`: the rational vectors of a space with
  the frame of `V₁ ⊕ V₂`, reindexed along a bijection, split as those of `V₁` and `V₂`.
* `TauCeti.FramedHermitianSpace.rationalVectors_sum`: the rational vectors of `V₁ ⊕ V₂` split as
  those of `V₁` and `V₂`.
-/

public section

open NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

/-- **The rational vectors along a splitting of the frame**: if the frame of `V` is that of
`V₁ ⊕ V₂` reindexed along `e : n₁ ⊕ n₂ ≃ n`, the rational vector of `V` with parts `γ₁`, `γ₂` along
`e` joins the rational vectors of `γ₁` for `V₁` and of `γ₂` for `V₂` along the splitting
`𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^n`. -/
theorem rationalVectors_of_blocks {V : FramedHermitianSpace E s} {V₁ : FramedHermitianSpace E s₁}
    {V₂ : FramedHermitianSpace E s₂} {e : n₁ ⊕ n₂ ≃ n}
    (hV : V.frame = ((V₁.sum V₂).reindex e).frame) (γ₁ : n₁ → E) (γ₂ : n₂ → E) :
    V.rationalVectors (Sum.elim γ₁ γ₂ ∘ e.symm) =
      adelicSplitEquiv E e (V₁.rationalVectors γ₁, V₂.rationalVectors γ₂) := by
  ext i <;> obtain ⟨i | i, rfl⟩ := e.surjective i <;>
    simp [rationalVectors_apply, hV, ← map_inv, coe_fromBlocksGL,
      Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, Function.comp_def]

/-- **The rational vectors of an orthogonal sum split**: the rational vector of `Sum.elim γ₁ γ₂`
for `V₁ ⊕ V₂` joins the rational vectors of `γ₁` for `V₁` and of `γ₂` for `V₂` along the
splitting `𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^{n₁ ⊕ n₂}`. -/
theorem rationalVectors_sum (V₁ : FramedHermitianSpace E s₁) (V₂ : FramedHermitianSpace E s₂)
    (γ₁ : n₁ → E) (γ₂ : n₂ → E) :
    (V₁.sum V₂).rationalVectors (Sum.elim γ₁ γ₂) =
      adelicSplitEquiv E (Equiv.refl _) (V₁.rationalVectors γ₁, V₂.rationalVectors γ₂) := by
  simpa using rationalVectors_of_blocks (V := V₁.sum V₂) (V₁ := V₁) (V₂ := V₂)
    (e := Equiv.refl _) (by simp) γ₁ γ₂

end TauCeti.FramedHermitianSpace
