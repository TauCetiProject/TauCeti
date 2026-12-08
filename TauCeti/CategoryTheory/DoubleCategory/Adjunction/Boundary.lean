/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Right.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Functor

/-!
# Evaluating changes of square boundaries

Pasting a globular cell at a path boundary acts on the evaluated square by whiskering
its evaluated component. The four operations include boundary changes through globular
isomorphisms. Horizontal globular cells evaluate in the original
hom-category; vertical globular cells evaluate as reversed conjugate pairs of specified
adjunctions. These formulas connect boundary changes of path squares to naturality of mates
in the ambient bicategory, including the comparison cells for identities and composites.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.

The proofs reuse Yuma Mizuno and Joël Riou's Mathlib mate correspondence and mixed
square/conjugate pasting laws, together with the existing horizontal naturality lemmas.
-/

public section

universe w v u

namespace TauCeti.Bicategory.leftAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
  {a b c d : B} {p p' : Path a b} {q q' : Path c d}
  {l l' : @Path B (adjunctionQuiver B) a c}
  {r r' : @Path B (adjunctionQuiver B) b d}

/-- Pasting above a square precomposes by the evaluated globular 2-cell
whiskered by the right boundary. -/
@[simp]
theorem cellEquiv_prependTop
    (β : (⟨p'⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p' q l r ((leftAdjointDoubleCategory B).prependTop β α) =
      (horizontalEvaluation B a b).map β ▷ r.evalAdjunction.l ≫ cellEquiv p q l r α := by
  rw [cellEquiv_apply, pathCellEquiv_apply,
    (leftAdjointDoubleProjection B).map_prependTop]
  erw [quintet.cellEquiv_prependTop]
  rw [cellEquiv_apply, pathCellEquiv_apply, horizontalEvaluation_map]
  simp only [Paths.evaluation_map₂]
  erw [Paths.whiskerRight_def, Path.whiskerRightEval_def]
  -- Abstract the evaluated adjoint before eliminating its equality with path evaluation.
  generalize_proofs
  generalize hR : r.evalAdjunction.l = R at *
  have hr : r.leftAdjoints.eval = R := r.leftAdjoints_eval.trans hR
  clear hR
  subst R
  simp only [Paths.comp₂_def, Category.assoc, Iso.inv_hom_id_assoc,
    eqToHom_refl, Category.id_comp]
  erw [eqToHom_refl, Category.id_comp]
  rfl

/-- Evaluating a change of top boundary precomposes by the inverse comparison,
whiskered by the left adjoint of the evaluated right boundary. -/
@[simp]
theorem cellEquiv_changeTop (e : (leftAdjointDoubleCategory B).HorizontalIso p p')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p' q l r ((leftAdjointDoubleCategory B).changeTop e α) =
      (horizontalEvaluation B a b).map e.inv ▷ r.evalAdjunction.l ≫ cellEquiv p q l r α := by
  rw [← (leftAdjointDoubleCategory B).prependTop_inv e]
  exact cellEquiv_prependTop e.inv α

/-- Pasting below a square postcomposes by the evaluated globular 2-cell
whiskered by the left boundary. -/
@[simp]
theorem cellEquiv_appendBottom
    (β : (⟨q⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q' l r ((leftAdjointDoubleCategory B).appendBottom β α) =
      cellEquiv p q l r α ≫ l.evalAdjunction.l ◁ (horizontalEvaluation B c d).map β := by
  rw [cellEquiv_apply, pathCellEquiv_apply,
    (leftAdjointDoubleProjection B).map_appendBottom]
  erw [quintet.cellEquiv_appendBottom]
  rw [cellEquiv_apply, pathCellEquiv_apply, horizontalEvaluation_map]
  simp only [Paths.evaluation_map₂]
  erw [Paths.whiskerLeft_def, Path.whiskerLeftEval_def]
  -- Abstract the evaluated adjoint before eliminating its equality with path evaluation.
  generalize_proofs
  generalize hL : l.evalAdjunction.l = L at *
  have hl : l.leftAdjoints.eval = L := l.leftAdjoints_eval.trans hL
  clear hL
  subst L
  simp only [Paths.comp₂_def, Category.assoc, eqToHom_refl, Category.comp_id]
  erw [Iso.inv_hom_id, Category.comp_id]
  rfl

/-- Evaluating a change of bottom boundary postcomposes by the forward comparison,
whiskered by the evaluated left adjoint. -/
@[simp]
theorem cellEquiv_changeBottom (e : (leftAdjointDoubleCategory B).HorizontalIso q q')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q' l r ((leftAdjointDoubleCategory B).changeBottom e α) =
      cellEquiv p q l r α ≫ l.evalAdjunction.l ◁ (horizontalEvaluation B c d).map e.hom := by
  rw [← (leftAdjointDoubleCategory B).appendBottom_hom e]
  exact cellEquiv_appendBottom e.hom α

/-- A horizontal globular isomorphism evaluates to its hom flanked by the globular unitors. -/
theorem cellEquiv_horizontalIso_hom {a b : B} {p q : Path a b}
    (e : (leftAdjointDoubleCategory B).HorizontalIso p q) :
    cellEquiv p q (@Path.nil B (adjunctionQuiver B) a)
        (@Path.nil B (adjunctionQuiver B) b) e.hom.cell =
      (ρ_ p.eval).hom ≫ (horizontalEvaluation B a b).map e.hom ≫ (λ_ q.eval).inv := by
  have hcb : (leftAdjointDoubleCategory B).changeBottom e
      ((leftAdjointDoubleCategory B).vId p) = e.hom.cell := by
    rw [StrictDoubleCategory.changeBottom_def]
    simp
  rw [← hcb, cellEquiv_changeBottom, cellEquiv_vId]
  erw [Category.assoc, ← Bicategory.leftUnitor_inv_naturality]
  -- The nil adjunctions evaluate to identity adjunctions.
  rfl

/-- Pasting to the left of a square postcomposes by the reversed left component
of the globular cell whiskered by the bottom boundary. -/
@[simp]
theorem cellEquiv_prependLeft
    (β : (⟨l'⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a c) ⟶ ⟨l⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l' r ((leftAdjointDoubleCategory B).prependLeft β α) =
      cellEquiv p q l r α ≫ verticalCellEquiv l' l β.cell ▷ q.eval := by
  rw [cellEquiv_apply, pathCellEquiv_apply,
    (leftAdjointDoubleProjection B).map_prependLeft]
  erw [quintet.cellEquiv_prependLeft]
  rw [cellEquiv_apply, pathCellEquiv_apply]
  erw [verticalCellEquiv_projection]
  dsimp only [HorizontalGlobular.edge]
  erw [Paths.whiskerRight_def, Path.whiskerRightEval_def]
  generalize_proofs
  generalize hL : l.evalAdjunction.l = L at *
  have hl : l.leftAdjoints.eval = L := l.leftAdjoints_eval.trans hL
  clear hL
  subst L
  generalize hL' : l'.evalAdjunction.l = L' at *
  have hl' : l'.leftAdjoints.eval = L' := l'.leftAdjoints_eval.trans hL'
  clear hL'
  subst L'
  simp only [Paths.comp₂_def, eqToHom_refl, Category.id_comp, Category.comp_id,
    Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  rfl

/-- Changing the left path postcomposes the evaluated square by the reversed left
component of the inverse conjugate comparison. -/
@[simp]
theorem cellEquiv_changeLeft (e : (leftAdjointDoubleCategory B).VerticalIso l l')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l' r ((leftAdjointDoubleCategory B).changeLeft e α) =
      cellEquiv p q l r α ≫ verticalCellEquiv l' l e.inv.cell ▷ q.eval := by
  rw [← (leftAdjointDoubleCategory B).prependLeft_inv e]
  exact cellEquiv_prependLeft e.inv α

/-- Pasting to the right of a square precomposes by the reversed left component
of the globular cell whiskered by the top boundary. -/
@[simp]
theorem cellEquiv_appendRight
    (β : (⟨r⟩ : (leftAdjointDoubleCategory B).VerticalGlobular b d) ⟶ ⟨r'⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l r' ((leftAdjointDoubleCategory B).appendRight β α) =
      p.eval ◁ verticalCellEquiv r r' β.cell ≫ cellEquiv p q l r α := by
  rw [cellEquiv_apply, pathCellEquiv_apply,
    (leftAdjointDoubleProjection B).map_appendRight]
  erw [quintet.cellEquiv_appendRight]
  rw [cellEquiv_apply, pathCellEquiv_apply]
  erw [verticalCellEquiv_projection]
  dsimp only [HorizontalGlobular.edge]
  erw [Paths.whiskerLeft_def, Path.whiskerLeftEval_def]
  generalize_proofs
  generalize hR : r.evalAdjunction.l = R at *
  have hr : r.leftAdjoints.eval = R := r.leftAdjoints_eval.trans hR
  clear hR
  subst R
  generalize hR' : r'.evalAdjunction.l = R' at *
  have hr' : r'.leftAdjoints.eval = R' := r'.leftAdjoints_eval.trans hR'
  clear hR'
  subst R'
  simp only [Paths.comp₂_def, eqToHom_refl, Category.id_comp, Category.comp_id,
    Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- Changing the right path precomposes the evaluated square by the reversed left
component of the forward conjugate comparison. -/
@[simp]
theorem cellEquiv_changeRight (e : (leftAdjointDoubleCategory B).VerticalIso r r')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l r' ((leftAdjointDoubleCategory B).changeRight e α) =
      p.eval ◁ verticalCellEquiv r r' e.hom.cell ≫ cellEquiv p q l r α := by
  rw [← (leftAdjointDoubleCategory B).appendRight_hom e]
  exact cellEquiv_appendRight e.hom α

end TauCeti.Bicategory.leftAdjointDoubleCategory

namespace TauCeti.Bicategory.rightAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory
open leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
  {a b c d : B} {p p' : Path a b} {q q' : Path c d}
  {l l' : @Path B (adjunctionQuiver B) a c}
  {r r' : @Path B (adjunctionQuiver B) b d}

/-- Taking mates after pasting above a square precomposes its mate by the
evaluated globular 2-cell whiskered by the left boundary's right adjoint. -/
theorem mates_map_prependTop
    (β : (⟨p'⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).prependTop β α) =
      l.evalAdjunction.r ◁ (horizontalEvaluation B a b).map β ≫
        (matesDoubleIso B).hom.map α := by
  rw [mates_map, cellEquiv_prependTop]
  erw [mates_map]
  exact l.evalAdjunction.adj.mateEquiv_whiskerRight_comp r.evalAdjunction.adj _ _

/-- Taking mates commutes with changing the top path: the inverse horizontal
comparison is whiskered on the left by the evaluated right adjoint. -/
theorem mates_map_changeTop (e : (leftAdjointDoubleCategory B).HorizontalIso p p')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).changeTop e α) =
      l.evalAdjunction.r ◁ (horizontalEvaluation B a b).map e.inv ≫
        (matesDoubleIso B).hom.map α := by
  rw [← (leftAdjointDoubleCategory B).prependTop_inv e]
  exact mates_map_prependTop e.inv α

/-- Taking mates after pasting below a square postcomposes its mate by the
evaluated globular 2-cell whiskered by the right boundary's right adjoint. -/
theorem mates_map_appendBottom
    (β : (⟨q⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).appendBottom β α) =
      (matesDoubleIso B).hom.map α ≫
        (horizontalEvaluation B c d).map β ▷ r.evalAdjunction.r := by
  rw [mates_map, cellEquiv_appendBottom, mates_map]
  exact l.evalAdjunction.adj.mateEquiv_comp_whiskerLeft r.evalAdjunction.adj _ _

/-- Taking mates commutes with changing the bottom path: the forward horizontal
comparison is whiskered on the right by the evaluated right boundary's right adjoint. -/
theorem mates_map_changeBottom (e : (leftAdjointDoubleCategory B).HorizontalIso q q')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).changeBottom e α) =
      (matesDoubleIso B).hom.map α ≫
        (horizontalEvaluation B c d).map e.hom ▷ r.evalAdjunction.r := by
  rw [← (leftAdjointDoubleCategory B).appendBottom_hom e]
  exact mates_map_appendBottom e.hom α

/-- Taking mates after pasting to the left precomposes its mate by the
conjugate right component whiskered by the top boundary. -/
theorem mates_map_prependLeft
    (β : (⟨l'⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a c) ⟶ ⟨l⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).prependLeft β α) =
      ((verticalEvaluation B a c).map β).unop.τr ▷ p.eval ≫
        (matesDoubleIso B).hom.map α := by
  rw [mates_map, cellEquiv_prependLeft, mates_map]
  erw [verticalEvaluation_map_τr, VerticalGlobular.homEquiv_apply]
  exact conjugateEquiv_mateEquiv_vcomp l'.evalAdjunction.adj l.evalAdjunction.adj
    r.evalAdjunction.adj (verticalCellEquiv l' l β.cell) (cellEquiv p q l r α)

/-- Changing the left adjunction path and taking mates uses the conjugate right
component of the inverse vertical comparison, including its specified unit and counit. -/
theorem mates_map_changeLeft (e : (leftAdjointDoubleCategory B).VerticalIso l l')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).changeLeft e α) =
      ((verticalEvaluation B a c).map e.inv).unop.τr ▷ p.eval ≫
        (matesDoubleIso B).hom.map α := by
  rw [← (leftAdjointDoubleCategory B).prependLeft_inv e]
  exact mates_map_prependLeft e.inv α

/-- Taking mates after pasting to the right postcomposes its mate by the
conjugate right component whiskered by the bottom boundary. -/
theorem mates_map_appendRight
    (β : (⟨r⟩ : (leftAdjointDoubleCategory B).VerticalGlobular b d) ⟶ ⟨r'⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).appendRight β α) =
      (matesDoubleIso B).hom.map α ≫
        q.eval ◁ ((verticalEvaluation B b d).map β).unop.τr := by
  rw [mates_map, cellEquiv_appendRight, mates_map]
  erw [verticalEvaluation_map_τr, VerticalGlobular.homEquiv_apply]
  exact mateEquiv_conjugateEquiv_vcomp l.evalAdjunction.adj r.evalAdjunction.adj
    r'.evalAdjunction.adj (cellEquiv p q l r α) (verticalCellEquiv r r' β.cell)

/-- Changing the right adjunction path and taking mates uses the conjugate right
component of the forward vertical comparison. -/
theorem mates_map_changeRight (e : (leftAdjointDoubleCategory B).VerticalIso r r')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).changeRight e α) =
      (matesDoubleIso B).hom.map α ≫
        q.eval ◁ ((verticalEvaluation B b d).map e.hom).unop.τr := by
  rw [← (leftAdjointDoubleCategory B).appendRight_hom e]
  exact mates_map_appendRight e.hom α

end TauCeti.Bicategory.rightAdjointDoubleCategory
