/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Conjugate block embeddings of products of general linear groups

A family of changes of basis identifies the smaller general linear groups with their
block images, even when the changes of basis vary independently across the factors.
-/

public section

open TauCeti Matrix

namespace Matrix.GeneralLinearGroup

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : σ → Type*} [∀ i, CommRing (A i)]

/-- Insert the identity block and express the resulting matrix in the given basis at each
coordinate of a product of general linear groups. -/
def piConjBlockHom (d : ∀ i, GL (ι ⊕ κ) (A i)) :
    (∀ i, GL ι (A i)) →* ∀ i, GL (ι ⊕ κ) (A i) :=
  MonoidHom.pi fun i ↦ (MulAut.conj (d i)⁻¹).toMonoidHom.comp
    (fromBlocksGL.comp ((MonoidHom.inl _ _).comp (Pi.evalMonoidHom _ i)))

/-- The block formula at one coordinate of the product. -/
@[simp] theorem piConjBlockHom_apply (d : ∀ i, GL (ι ⊕ κ) (A i))
    (x : ∀ i, GL ι (A i)) (i : σ) :
    piConjBlockHom d x i = (d i)⁻¹ * fromBlocksGL (x i, 1) * d i := (rfl)

/-- Conjugating back recovers the smaller block at every coordinate. -/
theorem piConjBlockHom_injective (d : ∀ i, GL (ι ⊕ κ) (A i)) :
    Function.Injective (piConjBlockHom d) := by
  intro x y h
  funext i
  have hxy := congrFun h i
  simp only [piConjBlockHom_apply, mul_right_cancel_iff, mul_left_cancel_iff] at hxy
  exact congrArg Prod.fst (fromBlocksGL_injective hxy)

end Matrix.GeneralLinearGroup
