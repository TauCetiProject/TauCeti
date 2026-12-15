/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import TauCeti.CategoryTheory.Bicategory.Adjunction.Opposite
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

/-!
# Square pasting under loose duality

Unwrapping the loose opposite sends Mathlib's pasting of left-adjoint squares to pasting of
right-adjoint squares. Horizontal pasting keeps the order of the two squares; vertical pasting
reverses it. No adjunction data are needed for these identities of globular cells. Both
loose-duality identities are derived from the general 1-cell opposite bicategory laws
(`CategoryTheory.Bicategory.unop2_leftAdjointSquare_hcomp` and
`CategoryTheory.Bicategory.unop2_leftAdjointSquare_vcomp`) via
`TauCeti.LooseOp.looseBicatToOp`.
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
  let α' : looseBicatToOp.map g ≫ looseBicatToOp.map l₂ ⟶
      looseBicatToOp.map l₁ ≫ looseBicatToOp.map h :=
    _root_.Bicategory.Opposite.op2 (a := (⟨e.obj.unlop⟩ : LooseBicat D)) (b := ⟨a.obj.unlop⟩)
      (f := l₂.unlop ⊙ g.unlop) (g := h.unlop ⊙ l₁.unlop) α.unlop
  let β' : looseBicatToOp.map h ≫ looseBicatToOp.map l₄ ⟶
      looseBicatToOp.map l₃ ≫ looseBicatToOp.map k :=
    _root_.Bicategory.Opposite.op2 (a := (⟨f.obj.unlop⟩ : LooseBicat D)) (b := ⟨b.obj.unlop⟩)
      (f := l₄.unlop ⊙ h.unlop) (g := k.unlop ⊙ l₃.unlop) β.unlop
  have hmap :
      looseBicatToOp.map₂ (Bicategory.leftAdjointSquare.hcomp α β) =
        Bicategory.leftAdjointSquare.hcomp α' β' :=
    eq_of_heq (looseBicatToOp.map₂_leftAdjointSquare_hcomp_heq α β
      (heq_of_eq (looseBicatToOp_map₂ α)) (heq_of_eq (looseBicatToOp_map₂ β)))
  have hunop := congrArg _root_.Bicategory.Opposite.Hom2.unop2 hmap
  rw [looseBicatToOp_map₂, _root_.Bicategory.Opposite.unop2_op2,
    Bicategory.unop2_leftAdjointSquare_hcomp] at hunop
  have hα' : α'.unop2 = α.unlop := _root_.Bicategory.Opposite.unop2_op2 _
  have hβ' : β'.unop2 = β.unlop := _root_.Bicategory.Opposite.unop2_op2 _
  rw [hα', hβ'] at hunop
  exact hunop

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
  let α' : looseBicatToOp.map g₁ ≫ looseBicatToOp.map l₂ ⟶
      looseBicatToOp.map l₁ ≫ looseBicatToOp.map h₁ :=
    _root_.Bicategory.Opposite.op2 (a := (⟨d.obj.unlop⟩ : LooseBicat D)) (b := ⟨a.obj.unlop⟩)
      (f := l₂.unlop ⊙ g₁.unlop) (g := h₁.unlop ⊙ l₁.unlop) α.unlop
  let β' : looseBicatToOp.map g₂ ≫ looseBicatToOp.map l₃ ⟶
      looseBicatToOp.map l₂ ≫ looseBicatToOp.map h₂ :=
    _root_.Bicategory.Opposite.op2 (a := (⟨f.obj.unlop⟩ : LooseBicat D)) (b := ⟨c.obj.unlop⟩)
      (f := l₃.unlop ⊙ g₂.unlop) (g := h₂.unlop ⊙ l₂.unlop) β.unlop
  have hmap :
      looseBicatToOp.map₂ (Bicategory.leftAdjointSquare.vcomp α β) =
        Bicategory.leftAdjointSquare.vcomp α' β' :=
    eq_of_heq (looseBicatToOp.map₂_leftAdjointSquare_vcomp_heq α β
      (heq_of_eq (looseBicatToOp_map₂ α)) (heq_of_eq (looseBicatToOp_map₂ β)))
  have hunop := congrArg _root_.Bicategory.Opposite.Hom2.unop2 hmap
  rw [looseBicatToOp_map₂, _root_.Bicategory.Opposite.unop2_op2,
    Bicategory.unop2_leftAdjointSquare_vcomp] at hunop
  have hα' : α'.unop2 = α.unlop := _root_.Bicategory.Opposite.unop2_op2 _
  have hβ' : β'.unop2 = β.unlop := _root_.Bicategory.Opposite.unop2_op2 _
  rw [hα', hβ'] at hunop
  exact hunop

end TauCeti.LooseOp
