/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Square pasting under loose duality

Unwrapping the loose opposite sends Mathlib's pasting of left-adjoint squares to pasting of
right-adjoint squares. Horizontal pasting keeps the order of the two squares; vertical pasting
reverses it. No adjunction data are needed for these identities of globular cells.
-/

public section

universe u v w x

namespace TauCeti.LooseOp

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Loose duality sends horizontal pasting of left-adjoint squares to horizontal pasting of
right-adjoint squares. -/
@[simp]
theorem unlop_leftAdjointSquare_hcomp {a b c d e f : LooseBicat (LooseOp D)}
    {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
    {l₁ : a ⟶ b} {l₂ : d ⟶ e} {l₃ : b ⟶ c} {l₄ : e ⟶ f}
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ≫ l₄ ⟶ l₃ ≫ k) :
    (Cell.unlop (Bicategory.leftAdjointSquare.hcomp α β) :
      Globular ((l₄.unlop ⊙ l₂.unlop) ⊙ g.unlop) (k.unlop ⊙ (l₃.unlop ⊙ l₁.unlop))) =
      Bicategory.rightAdjointSquare.hcomp (B := LooseBicat D)
        (a := ⟨d.obj.unlop⟩) (b := ⟨e.obj.unlop⟩) (c := ⟨f.obj.unlop⟩)
        (d := ⟨a.obj.unlop⟩) (e := ⟨b.obj.unlop⟩) (f := ⟨c.obj.unlop⟩)
        α.unlop β.unlop := by
  simp only [Bicategory.leftAdjointSquare.hcomp, Bicategory.rightAdjointSquare.hcomp,
    LooseBicat.comp₂_def, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    LooseBicat.associator_hom, LooseBicat.associator_inv, unlop_globular_comp,
    unlop_globular_whiskerLeft, unlop_globular_whiskerRight, unlop_associator,
    unlop_associatorInv]

/-- Loose duality reverses vertical pasting of left-adjoint squares into vertical pasting of
right-adjoint squares. -/
@[simp]
theorem unlop_leftAdjointSquare_vcomp {a b c d e f : LooseBicat (LooseOp D)}
    {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f}
    {l₁ : a ⟶ b} {l₂ : c ⟶ d} {l₃ : e ⟶ f}
    (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) :
    (Cell.unlop (Bicategory.leftAdjointSquare.vcomp α β) :
      Globular (l₃.unlop ⊙ (g₂.unlop ⊙ g₁.unlop)) ((h₂.unlop ⊙ h₁.unlop) ⊙ l₁.unlop)) =
      Bicategory.rightAdjointSquare.vcomp (B := LooseBicat D)
        (a := ⟨e.obj.unlop⟩) (b := ⟨f.obj.unlop⟩) (c := ⟨c.obj.unlop⟩)
        (d := ⟨d.obj.unlop⟩) (e := ⟨a.obj.unlop⟩) (f := ⟨b.obj.unlop⟩)
        β.unlop α.unlop := by
  simp only [Bicategory.leftAdjointSquare.vcomp, Bicategory.rightAdjointSquare.vcomp,
    LooseBicat.comp₂_def, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    LooseBicat.associator_hom, LooseBicat.associator_inv, unlop_globular_comp,
    unlop_globular_whiskerLeft, unlop_globular_whiskerRight, unlop_associator,
    unlop_associatorInv]

end TauCeti.LooseOp
