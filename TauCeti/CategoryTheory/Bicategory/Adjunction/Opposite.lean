/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# Square pasting in the 1-cell opposite bicategory

Unwrapping the 1-cell opposite `Bᵒᵖ` of a bicategory `B` sends Mathlib's pasting of
left-adjoint squares to pasting of right-adjoint squares. Horizontal pasting preserves the order
of the two squares, while vertical pasting reverses it. No adjunction data are required for these
2-cell identities.

## Main results

* `CategoryTheory.Bicategory.unop2_leftAdjointSquare_hcomp`: unwrapping `leftAdjointSquare.hcomp`
  in `Bᵒᵖ` gives `rightAdjointSquare.hcomp` in `B`.
* `CategoryTheory.Bicategory.unop2_leftAdjointSquare_vcomp`: unwrapping `leftAdjointSquare.vcomp`
  in `Bᵒᵖ` reverses the order into `rightAdjointSquare.vcomp` in `B`.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

open _root_.Bicategory.Opposite

variable {B : Type u} [Bicategory.{w, v} B]

/-- Unwrapping the 1-cell opposite sends horizontal pasting of left-adjoint squares to
horizontal pasting of right-adjoint squares. -/
@[simp]
theorem unop2_leftAdjointSquare_hcomp {a b c d e f : Bᵒᵖ}
    {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
    {l₁ : a ⟶ b} {l₂ : d ⟶ e} {l₃ : b ⟶ c} {l₄ : e ⟶ f}
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ≫ l₄ ⟶ l₃ ≫ k) :
    (leftAdjointSquare.hcomp α β).unop2 = rightAdjointSquare.hcomp α.unop2 β.unop2 := by
  simp only [leftAdjointSquare.hcomp, rightAdjointSquare.hcomp, unop2_comp,
    bicategory_whiskerLeft_unop2, bicategory_whiskerRight_unop2,
    bicategory_associator_hom_unop2, bicategory_associator_inv_unop2]

/-- Unwrapping the 1-cell opposite reverses vertical pasting of left-adjoint squares into
vertical pasting of right-adjoint squares. -/
@[simp]
theorem unop2_leftAdjointSquare_vcomp {a b c d e f : Bᵒᵖ}
    {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f}
    {l₁ : a ⟶ b} {l₂ : c ⟶ d} {l₃ : e ⟶ f}
    (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) :
    (leftAdjointSquare.vcomp α β).unop2 = rightAdjointSquare.vcomp β.unop2 α.unop2 := by
  simp only [leftAdjointSquare.vcomp, rightAdjointSquare.vcomp, unop2_comp,
    bicategory_whiskerLeft_unop2, bicategory_whiskerRight_unop2,
    bicategory_associator_hom_unop2, bicategory_associator_inv_unop2]

end CategoryTheory.Bicategory
