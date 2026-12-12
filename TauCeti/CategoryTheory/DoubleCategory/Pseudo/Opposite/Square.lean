/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import TauCeti.CategoryTheory.Bicategory.Adjunction.Opposite
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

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
  have hmap :
      looseBicatToOp.toPseudofunctor.map₂ (Bicategory.leftAdjointSquare.hcomp α β) =
        Bicategory.leftAdjointSquare.hcomp (B := (LooseBicat D)ᵒᵖ)
          (g := looseBicatToOp.map g) (h := looseBicatToOp.map h) (k := looseBicatToOp.map k)
          (l₁ := looseBicatToOp.map l₁) (l₂ := looseBicatToOp.map l₂)
          (l₃ := looseBicatToOp.map l₃) (l₄ := looseBicatToOp.map l₄)
          (looseBicatToOp.map₂ α) (looseBicatToOp.map₂ β) := by
    simp only [Bicategory.leftAdjointSquare.hcomp, PrelaxFunctor.map₂_comp,
      Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv,
      StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
    -- `looseBicatToOp.map` preserves composition definitionally; `erw` cancels the strict
    -- `eqToHom` transports and resulting identity terms.
    repeat erw [eqToHom_refl]
    repeat erw [Bicategory.whiskerLeft_id]
    repeat erw [Bicategory.id_whiskerRight]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    rfl
  have hunop := congrArg _root_.Bicategory.Opposite.Hom2.unop2 hmap
  -- `looseBicatToOp.map` preserves composition definitionally and `(looseBicatToOp.map₂ _).unop2`
  -- is `Cell.unlop` definitionally, so `unop2_leftAdjointSquare_hcomp` applies after reduction.
  erw [Bicategory.unop2_leftAdjointSquare_hcomp] at hunop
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
  have hmap :
      looseBicatToOp.toPseudofunctor.map₂ (Bicategory.leftAdjointSquare.vcomp α β) =
        Bicategory.leftAdjointSquare.vcomp (B := (LooseBicat D)ᵒᵖ)
          (g₁ := looseBicatToOp.map g₁) (g₂ := looseBicatToOp.map g₂)
          (h₁ := looseBicatToOp.map h₁) (h₂ := looseBicatToOp.map h₂)
          (l₁ := looseBicatToOp.map l₁) (l₂ := looseBicatToOp.map l₂)
          (l₃ := looseBicatToOp.map l₃)
          (looseBicatToOp.map₂ α) (looseBicatToOp.map₂ β) := by
    simp only [Bicategory.leftAdjointSquare.vcomp, PrelaxFunctor.map₂_comp,
      Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv,
      StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
    -- `looseBicatToOp.map` preserves composition definitionally; `erw` cancels the strict
    -- `eqToHom` transports and resulting identity terms.
    repeat erw [eqToHom_refl]
    repeat erw [Bicategory.whiskerLeft_id]
    repeat erw [Bicategory.id_whiskerRight]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    rfl
  have hunop := congrArg _root_.Bicategory.Opposite.Hom2.unop2 hmap
  -- `looseBicatToOp.map` preserves composition definitionally and `(looseBicatToOp.map₂ _).unop2`
  -- is `Cell.unlop` definitionally, so `unop2_leftAdjointSquare_vcomp` applies after reduction.
  erw [Bicategory.unop2_leftAdjointSquare_vcomp] at hunop
  exact hunop

end TauCeti.LooseOp
