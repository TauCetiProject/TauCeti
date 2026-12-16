/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Globular

/-!
# Evaluating boundary actions and globular naturality under mates

Pasting a globular cell onto any of the four path boundaries of a square acts on the evaluated
square by whiskering its evaluated component. Horizontal globular cells evaluate in the original
hom-category; vertical globular cells evaluate as reversed conjugate pairs of specified
adjunctions. When a boundary comparison evaluates to an identity, the
`cellEquiv_change*_heq_*` lemmas show that the evaluated square is unchanged up to the boundary
equality.

For arbitrary (not necessarily invertible) horizontal globular 2-cells and conjugate pairs of
adjunctions, taking mates commutes with these boundary actions in both directions of the mates
double isomorphism. Specializing to globular isomorphisms recovers the boundary-change
naturality formulas used for path-representation comparisons.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.

The proofs reuse Yuma Mizuno and Joël Riou's Mathlib mate correspondence and mixed
square/conjugate pasting laws, together with the existing horizontal and vertical globular
evaluation lemmas.
-/

public section

universe w v u

namespace TauCeti.Bicategory.leftAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
  {a b c d : B} {p p' : Path a b} {q q' : Path c d}
  {l l' : @Path B (adjunctionQuiver B) a c}
  {r r' : @Path B (adjunctionQuiver B) b d}

/-- Evaluating a top-prepended horizontal globular cell precomposes by its evaluation,
whiskered by the left adjoint of the evaluated right boundary. -/
@[simp]
theorem cellEquiv_prependTop
    (σ : (⟨p'⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p' q l r ((leftAdjointDoubleCategory B).prependTop σ α) =
      (horizontalEvaluation B a b).map σ ▷ r.evalAdjunction.l ≫ cellEquiv p q l r α := by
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

/-- Evaluating a bottom-appended horizontal globular cell postcomposes by its evaluation,
whiskered by the evaluated left adjoint. -/
@[simp]
theorem cellEquiv_appendBottom
    (σ : (⟨q⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q' l r ((leftAdjointDoubleCategory B).appendBottom σ α) =
      cellEquiv p q l r α ≫ l.evalAdjunction.l ◁ (horizontalEvaluation B c d).map σ := by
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

/-- Prepending a vertical globular cell on the left postcomposes the evaluated square by its
reversed left component. -/
@[simp]
theorem cellEquiv_prependLeft
    (τ : (⟨l'⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a c) ⟶ ⟨l⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l' r ((leftAdjointDoubleCategory B).prependLeft τ α) =
      cellEquiv p q l r α ≫ verticalCellEquiv l' l τ.cell ▷ q.eval := by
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

/-- Appending a vertical globular cell on the right precomposes the evaluated square by its
reversed left component. -/
@[simp]
theorem cellEquiv_appendRight
    (τ : (⟨r⟩ : (leftAdjointDoubleCategory B).VerticalGlobular b d) ⟶ ⟨r'⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l r' ((leftAdjointDoubleCategory B).appendRight τ α) =
      p.eval ◁ verticalCellEquiv r r' τ.cell ≫ cellEquiv p q l r α := by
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

/-- Evaluating a change of top boundary precomposes by the inverse comparison,
whiskered by the left adjoint of the evaluated right boundary. -/
@[simp]
theorem cellEquiv_changeTop (e : (leftAdjointDoubleCategory B).HorizontalIso p p')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p' q l r ((leftAdjointDoubleCategory B).changeTop e α) =
      (horizontalEvaluation B a b).map e.inv ▷ r.evalAdjunction.l ≫ cellEquiv p q l r α := by
  rw [changeTop_eq_prependTop, cellEquiv_prependTop]

/-- Evaluating a change of bottom boundary postcomposes by the forward comparison,
whiskered by the evaluated left adjoint. -/
@[simp]
theorem cellEquiv_changeBottom (e : (leftAdjointDoubleCategory B).HorizontalIso q q')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q' l r ((leftAdjointDoubleCategory B).changeBottom e α) =
      cellEquiv p q l r α ≫ l.evalAdjunction.l ◁ (horizontalEvaluation B c d).map e.hom := by
  rw [changeBottom_eq_appendBottom, cellEquiv_appendBottom]

/-- Changing the left path postcomposes the evaluated square by the reversed left
component of the inverse conjugate comparison. -/
@[simp]
theorem cellEquiv_changeLeft (e : (leftAdjointDoubleCategory B).VerticalIso l l')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l' r ((leftAdjointDoubleCategory B).changeLeft e α) =
      cellEquiv p q l r α ≫ verticalCellEquiv l' l e.inv.cell ▷ q.eval := by
  rw [changeLeft_eq_prependLeft, cellEquiv_prependLeft]

/-- Changing the right path precomposes the evaluated square by the reversed left
component of the forward conjugate comparison. -/
@[simp]
theorem cellEquiv_changeRight (e : (leftAdjointDoubleCategory B).VerticalIso r r')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l r' ((leftAdjointDoubleCategory B).changeRight e α) =
      p.eval ◁ verticalCellEquiv r r' e.hom.cell ≫ cellEquiv p q l r α := by
  rw [changeRight_eq_appendRight, cellEquiv_appendRight]

/-- A change of top boundary whose inverse comparison evaluates to an identity leaves the
evaluated square unchanged up to the boundary equality. -/
theorem cellEquiv_changeTop_heq_of_inv_heq (e : (leftAdjointDoubleCategory B).HorizontalIso p p')
    (hp : p'.eval = p.eval) (he : (horizontalEvaluation B a b).map e.inv ≍ 𝟙 p.eval)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p' q l r ((leftAdjointDoubleCategory B).changeTop e α) ≍
      cellEquiv p q l r α := by
  -- `hp` is used to turn `he` into an `eqToHom`: a heterogeneous equality of `2`-cells alone does
  -- not determine their source `1`-morphisms.
  rw [cellEquiv_changeTop]
  have hp' : (horizontalEvaluation B a b).obj ⟨p'⟩ = (horizontalEvaluation B a b).obj ⟨p⟩ := by
    rw [horizontalEvaluation_obj, horizontalEvaluation_obj, hp]
  have he' : (horizontalEvaluation B a b).map e.inv = eqToHom hp' :=
    eq_of_heq (he.trans (eqToHom_heq_id_cod _ _ hp').symm)
  rw [he', eqToHom_whiskerRight]
  exact eqToHom_comp_heq _ _

/-- A change of bottom boundary whose forward comparison evaluates to an identity leaves the
evaluated square unchanged up to the boundary equality. -/
theorem cellEquiv_changeBottom_heq_of_hom_heq
    (e : (leftAdjointDoubleCategory B).HorizontalIso q q')
    (hq : q'.eval = q.eval) (he : (horizontalEvaluation B c d).map e.hom ≍ 𝟙 q.eval)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q' l r ((leftAdjointDoubleCategory B).changeBottom e α) ≍
      cellEquiv p q l r α := by
  -- As for `cellEquiv_changeTop_heq_of_inv_heq`, `hq` turns `he` into an `eqToHom`.
  rw [cellEquiv_changeBottom]
  have hq' : (horizontalEvaluation B c d).obj ⟨q'⟩ = q.eval := by rw [horizontalEvaluation_obj, hq]
  have he' : (horizontalEvaluation B c d).map e.hom = eqToHom hq'.symm :=
    eq_of_heq (he.trans (eqToHom_heq_id_dom _ _ hq'.symm).symm)
  rw [he', whiskerLeft_eqToHom]
  exact comp_eqToHom_heq _ _

/-- A change of left boundary whose inverse comparison evaluates to an equality transport leaves
the evaluated square unchanged up to that transport. -/
theorem cellEquiv_changeLeft_heq_of_inv_eq
    (e : (leftAdjointDoubleCategory B).transpose.HorizontalIso l l')
    (hl : l.evalAdjunction = l'.evalAdjunction)
    (he : (verticalEvaluation B a c).map e.inv = eqToHom (congrArg Opposite.op hl.symm))
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l' r ((leftAdjointDoubleCategory B).changeLeft e α) ≍
      cellEquiv p q l r α := by
  rw [cellEquiv_changeLeft,
    verticalCellEquiv_eq_eqToHom_of_verticalEvaluation_map_eq B e.inv hl he, eqToHom_whiskerRight]
  exact comp_eqToHom_heq _ _

/-- A change of right boundary whose forward comparison evaluates to an equality transport
leaves the evaluated square unchanged up to that transport. -/
theorem cellEquiv_changeRight_heq_of_hom_eq
    (e : (leftAdjointDoubleCategory B).transpose.HorizontalIso r r')
    (hr : r'.evalAdjunction = r.evalAdjunction)
    (he : (verticalEvaluation B b d).map e.hom = eqToHom (congrArg Opposite.op hr.symm))
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l r' ((leftAdjointDoubleCategory B).changeRight e α) ≍
      cellEquiv p q l r α := by
  rw [cellEquiv_changeRight,
    verticalCellEquiv_eq_eqToHom_of_verticalEvaluation_map_eq B e.hom hr he, whiskerLeft_eqToHom]
  exact eqToHom_comp_heq _ _

end TauCeti.Bicategory.leftAdjointDoubleCategory

namespace TauCeti.Bicategory.rightAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory
open leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
  {a b c d : B} {p p' : Path a b} {q q' : Path c d}
  {l l' : @Path B (adjunctionQuiver B) a c}
  {r r' : @Path B (adjunctionQuiver B) b d}

/-- Taking mates sends a horizontal globular cell of `L(B)` to its evaluation flanked by the
right-adjoint globular unitors. -/
theorem mates_map_horizontalGlobular {a b : B} {p q : Path a b}
    (σ : (⟨p⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨q⟩) :
    (matesDoubleIso B).hom.map σ.cell =
      (λ_ p.eval).hom ≫ (leftAdjointDoubleCategory.horizontalEvaluation B a b).map σ ≫
        (ρ_ q.eval).inv := by
  rw [mates_map]
  -- `σ.cell` has `edgeId` vertical boundaries, which are defeq to `@Path.nil`.
  erw [cellEquiv_horizontalGlobular]
  -- The nil vertical boundaries evaluate to identity adjunctions.
  exact mateEquiv_adjunction_id ((leftAdjointDoubleCategory.horizontalEvaluation B a b).map σ)

private theorem mates_inv_horizontalGlobularFunctor_map {a b : B} {p q : Path a b}
    (σ : (⟨p⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨q⟩) :
    ((matesDoubleIso B).inv.horizontalGlobularFunctor a b).map σ =
      (⟨(leftAdjointDoubleCategory.mateCellEquiv B).symm σ.cell⟩ :
        (⟨p⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨q⟩) := by
  apply HorizontalGlobular.hom_ext
  rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell]
  exact DoubleCategoryStruct.Cell.cast_rfl _

private theorem mates_inv_verticalGlobularFunctor_map {a c : B}
    {l l' : @Path B (adjunctionQuiver B) a c}
    (τ : (⟨l⟩ : (rightAdjointDoubleCategory B).VerticalGlobular a c) ⟶ ⟨l'⟩) :
    ((matesDoubleIso B).inv.verticalGlobularFunctor a c).map τ =
      (⟨(leftAdjointDoubleCategory.mateCellEquiv B).symm τ.cell⟩ :
        (⟨l⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a c) ⟶ ⟨l'⟩) := by
  apply HorizontalGlobular.hom_ext
  rw [StrictDoubleFunctor.verticalGlobularFunctor_map_cell]
  exact DoubleCategoryStruct.Cell.cast_rfl _

private theorem horizontalEvaluation_mates_inv_cell {a b : B} {p q : Path a b}
    (σ : (⟨p⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨q⟩) :
    (leftAdjointDoubleCategory.horizontalEvaluation B a b).map
        (⟨(leftAdjointDoubleCategory.mateCellEquiv B).symm σ.cell⟩ :
          (⟨p⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨q⟩) =
      (λ_ p.eval).inv ≫ σ.cell ≫ (ρ_ q.eval).hom := by
  have h := mates_map_horizontalGlobular
    (⟨(leftAdjointDoubleCategory.mateCellEquiv B).symm σ.cell⟩ :
      (⟨p⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨q⟩)
  have hl : (matesDoubleIso B).hom.map
      ((⟨(leftAdjointDoubleCategory.mateCellEquiv B).symm σ.cell⟩ :
        (⟨p⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨q⟩).cell) = σ.cell :=
    (leftAdjointDoubleCategory.mateCellEquiv B).apply_symm_apply σ.cell
  rw [hl] at h
  -- Unfold `horizontalEvaluation` object wrappers so the flanking unitors cancel.
  erw [← Iso.inv_comp_eq, Iso.eq_comp_inv, Category.assoc] at h
  exact h.symm

/-- Taking the inverse mate of a right-adjoint horizontal globular cell and evaluating removes
its flanking globular unitors. -/
@[simp]
theorem horizontalEvaluation_mates_inv_map {a b : B} {p q : Path a b}
    (σ : (⟨p⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨q⟩) :
    (leftAdjointDoubleCategory.horizontalEvaluation B a b).map
        (((matesDoubleIso B).inv.horizontalGlobularFunctor a b).map σ) =
      (λ_ p.eval).inv ≫ σ.cell ≫ (ρ_ q.eval).hom :=
  (congrArg (leftAdjointDoubleCategory.horizontalEvaluation B a b).map
    (mates_inv_horizontalGlobularFunctor_map σ)).trans
    (horizontalEvaluation_mates_inv_cell σ)

/-- Taking mates commutes with prepending an arbitrary horizontal globular cell on the top. -/
theorem mates_map_prependTop
    (σ : (⟨p'⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).prependTop σ α) =
      l.evalAdjunction.r ◁ (leftAdjointDoubleCategory.horizontalEvaluation B a b).map σ ≫
        (matesDoubleIso B).hom.map α := by
  rw [mates_map, cellEquiv_prependTop]
  exact (l.evalAdjunction.adj.mateEquiv_whiskerRight_comp r.evalAdjunction.adj _ _).trans
    (congrArg (fun x ↦ l.evalAdjunction.r ◁
        (leftAdjointDoubleCategory.horizontalEvaluation B a b).map σ ≫ x)
      (mates_map α).symm)

/-- Taking mates commutes with appending an arbitrary horizontal globular cell on the bottom. -/
theorem mates_map_appendBottom
    (σ : (⟨q⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).appendBottom σ α) =
      (matesDoubleIso B).hom.map α ≫
        (leftAdjointDoubleCategory.horizontalEvaluation B c d).map σ ▷ r.evalAdjunction.r := by
  rw [mates_map, cellEquiv_appendBottom, mates_map]
  exact l.evalAdjunction.adj.mateEquiv_comp_whiskerLeft r.evalAdjunction.adj _ _

/-- Prepending a vertical globular cell on the left and taking mates precomposes by its
conjugate right component, including its specified unit and counit. -/
theorem mates_map_prependLeft
    (τ : (⟨l'⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a c) ⟶ ⟨l⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).prependLeft τ α) =
      ((leftAdjointDoubleCategory.verticalEvaluation B a c).map τ).unop.τr ▷ p.eval ≫
        (matesDoubleIso B).hom.map α := by
  rw [mates_map, cellEquiv_prependLeft, mates_map,
    leftAdjointDoubleCategory.verticalEvaluation_map_τr, VerticalGlobular.homEquiv_apply]
  exact conjugateEquiv_mateEquiv_vcomp l'.evalAdjunction.adj l.evalAdjunction.adj
    r.evalAdjunction.adj (leftAdjointDoubleCategory.verticalCellEquiv l' l τ.cell)
    (cellEquiv p q l r α)

/-- Appending a vertical globular cell on the right and taking mates postcomposes by its
conjugate right component. -/
theorem mates_map_appendRight
    (τ : (⟨r⟩ : (leftAdjointDoubleCategory B).VerticalGlobular b d) ⟶ ⟨r'⟩)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).appendRight τ α) =
      (matesDoubleIso B).hom.map α ≫
        q.eval ◁ ((leftAdjointDoubleCategory.verticalEvaluation B b d).map τ).unop.τr := by
  rw [mates_map, cellEquiv_appendRight, mates_map,
    leftAdjointDoubleCategory.verticalEvaluation_map_τr, VerticalGlobular.homEquiv_apply]
  exact mateEquiv_conjugateEquiv_vcomp l.evalAdjunction.adj r.evalAdjunction.adj
    r'.evalAdjunction.adj (cellEquiv p q l r α)
    (leftAdjointDoubleCategory.verticalCellEquiv r r' τ.cell)

private theorem right_eq_mates_hom_map_of_inv_eq
    {β : (rightAdjointDoubleCategory B).Cell p q l r}
    {α : (leftAdjointDoubleCategory B).Cell p q l r}
    (h : (matesDoubleIso B).inv.map β = α) :
    β = (matesDoubleIso B).hom.map α :=
  (mates_map_inv_map β).symm.trans (congrArg (matesDoubleIso B).hom.map h)

private theorem mates_inv_map_prependTop
    (σ : (⟨p'⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).prependTop σ β) =
      (leftAdjointDoubleCategory B).prependTop
        (⟨(leftAdjointDoubleCategory.mateCellEquiv B).symm σ.cell⟩ :
          (⟨p'⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p⟩)
        ((leftAdjointDoubleCategory.mateCellEquiv B).symm β) :=
  (StrictDoubleFunctor.map_prependTop (matesDoubleIso B).inv σ β).trans
    (congrArg (fun x ↦ (leftAdjointDoubleCategory B).prependTop x _)
      (mates_inv_horizontalGlobularFunctor_map σ))

private theorem mates_inv_map_appendBottom
    (σ : (⟨q⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).appendBottom σ β) =
      (leftAdjointDoubleCategory B).appendBottom
        (⟨(leftAdjointDoubleCategory.mateCellEquiv B).symm σ.cell⟩ :
          (⟨q⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular c d) ⟶ ⟨q'⟩)
        ((leftAdjointDoubleCategory.mateCellEquiv B).symm β) :=
  (StrictDoubleFunctor.map_appendBottom (matesDoubleIso B).inv σ β).trans
    (congrArg (fun x ↦ (leftAdjointDoubleCategory B).appendBottom x _)
      (mates_inv_horizontalGlobularFunctor_map σ))

private theorem mates_inv_map_prependLeft
    (τ : (⟨l'⟩ : (rightAdjointDoubleCategory B).VerticalGlobular a c) ⟶ ⟨l⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).prependLeft τ β) =
      (leftAdjointDoubleCategory B).prependLeft
        (⟨(leftAdjointDoubleCategory.mateCellEquiv B).symm τ.cell⟩ :
          (⟨l'⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a c) ⟶ ⟨l⟩)
        ((leftAdjointDoubleCategory.mateCellEquiv B).symm β) :=
  (StrictDoubleFunctor.map_prependLeft (matesDoubleIso B).inv τ β).trans
    (congrArg (fun x ↦ (leftAdjointDoubleCategory B).prependLeft x _)
      (mates_inv_verticalGlobularFunctor_map τ))

private theorem mates_inv_map_appendRight
    (τ : (⟨r⟩ : (rightAdjointDoubleCategory B).VerticalGlobular b d) ⟶ ⟨r'⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).appendRight τ β) =
      (leftAdjointDoubleCategory B).appendRight
        (⟨(leftAdjointDoubleCategory.mateCellEquiv B).symm τ.cell⟩ :
          (⟨r⟩ : (leftAdjointDoubleCategory B).VerticalGlobular b d) ⟶ ⟨r'⟩)
        ((leftAdjointDoubleCategory.mateCellEquiv B).symm β) :=
  (StrictDoubleFunctor.map_appendRight (matesDoubleIso B).inv τ β).trans
    (congrArg (fun x ↦ (leftAdjointDoubleCategory B).appendRight x _)
      (mates_inv_verticalGlobularFunctor_map τ))

/-- Prepending a horizontal globular cell on the top of a right-adjoint square removes its
unitors and whiskers on the left by the evaluated left right-adjoint. -/
@[simp]
theorem prependTop_eq
    (σ : (⟨p'⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (rightAdjointDoubleCategory B).prependTop σ β =
      l.evalAdjunction.r ◁ ((λ_ p'.eval).inv ≫ σ.cell ≫ (ρ_ p.eval).hom) ≫ β := by
  rw [right_eq_mates_hom_map_of_inv_eq (mates_inv_map_prependTop σ β),
    mates_map_prependTop, horizontalEvaluation_mates_inv_cell]
  exact congrArg (l.evalAdjunction.r ◁ _ ≫ ·)
    ((leftAdjointDoubleCategory.mateCellEquiv B).apply_symm_apply β)

/-- Appending a horizontal globular cell on the bottom of a right-adjoint square removes its
unitors and whiskers on the right by the evaluated right right-adjoint. -/
@[simp]
theorem appendBottom_eq
    (σ : (⟨q⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (rightAdjointDoubleCategory B).appendBottom σ β =
      β ≫ ((λ_ q.eval).inv ≫ σ.cell ≫ (ρ_ q'.eval).hom) ▷ r.evalAdjunction.r := by
  rw [right_eq_mates_hom_map_of_inv_eq (mates_inv_map_appendBottom σ β),
    mates_map_appendBottom, horizontalEvaluation_mates_inv_cell]
  exact congrArg (· ≫ _ ▷ r.evalAdjunction.r)
    ((leftAdjointDoubleCategory.mateCellEquiv B).apply_symm_apply β)

/-- Prepending a vertical globular cell on the left of a right-adjoint square removes its
unitors and precomposes by its right component whiskered on the top path. -/
@[simp]
theorem prependLeft_eq
    (τ : (⟨l'⟩ : (rightAdjointDoubleCategory B).VerticalGlobular a c) ⟶ ⟨l⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (rightAdjointDoubleCategory B).prependLeft τ β =
      rightAdjointDoubleCategory.verticalCellEquiv l' l τ.cell ▷ p.eval ≫ β := by
  rw [right_eq_mates_hom_map_of_inv_eq (mates_inv_map_prependLeft τ β),
    mates_map_prependLeft, ← mates_inv_verticalGlobularFunctor_map]
  exact congrArg₂ (· ▷ p.eval ≫ ·)
    (rightAdjointDoubleCategory.verticalEvaluation_map_τr τ)
    ((leftAdjointDoubleCategory.mateCellEquiv B).apply_symm_apply β)

/-- Appending a vertical globular cell on the right of a right-adjoint square removes its
unitors and postcomposes by its right component whiskered on the bottom path. -/
@[simp]
theorem appendRight_eq
    (τ : (⟨r⟩ : (rightAdjointDoubleCategory B).VerticalGlobular b d) ⟶ ⟨r'⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (rightAdjointDoubleCategory B).appendRight τ β =
      β ≫ q.eval ◁ rightAdjointDoubleCategory.verticalCellEquiv r r' τ.cell := by
  rw [right_eq_mates_hom_map_of_inv_eq (mates_inv_map_appendRight τ β),
    mates_map_appendRight, ← mates_inv_verticalGlobularFunctor_map]
  exact congrArg₂ (· ≫ q.eval ◁ ·)
    ((leftAdjointDoubleCategory.mateCellEquiv B).apply_symm_apply β)
    (rightAdjointDoubleCategory.verticalEvaluation_map_τr τ)

private theorem horizontalEvaluation_map_mk {a b : B} {p q : Path a b}
    (σ : (⟨p⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨q⟩) :
    ((rightAdjointDoubleCategory.horizontalEvaluation B a b).map σ : p.eval ⟶ q.eval) =
      (λ_ p.eval).inv ≫ σ.cell ≫ (ρ_ q.eval).hom :=
  (rightAdjointDoubleCategory.horizontalEvaluation_map σ).trans
    (rightAdjointDoubleCategory.horizontalCellEquiv_apply p q σ.cell)

/-- Changing the top path of a right-adjoint square precomposes by the inverse horizontal
evaluation whiskered on the left by the evaluated left right-adjoint. -/
@[simp]
theorem changeTop_eq (e : (rightAdjointDoubleCategory B).HorizontalIso p p')
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (rightAdjointDoubleCategory B).changeTop e β =
      l.evalAdjunction.r ◁ (rightAdjointDoubleCategory.horizontalEvaluation B a b).map e.inv ≫
        β := by
  rw [changeTop_eq_prependTop, prependTop_eq]
  exact congrArg (fun σ ↦ l.evalAdjunction.r ◁ σ ≫ β) (horizontalEvaluation_map_mk e.inv).symm

/-- Changing the bottom path of a right-adjoint square postcomposes by the forward horizontal
evaluation whiskered on the right by the evaluated right right-adjoint. -/
@[simp]
theorem changeBottom_eq (e : (rightAdjointDoubleCategory B).HorizontalIso q q')
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (rightAdjointDoubleCategory B).changeBottom e β =
      β ≫
        (rightAdjointDoubleCategory.horizontalEvaluation B c d).map e.hom ▷ r.evalAdjunction.r := by
  rw [changeBottom_eq_appendBottom, appendBottom_eq]
  exact congrArg (fun σ ↦ β ≫ σ ▷ r.evalAdjunction.r) (horizontalEvaluation_map_mk e.hom).symm

/-- Changing the left adjunction path of a right-adjoint square precomposes by the right
component of the inverse conjugate comparison. -/
@[simp]
theorem changeLeft_eq (e : (rightAdjointDoubleCategory B).VerticalIso l l')
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (rightAdjointDoubleCategory B).changeLeft e β =
      rightAdjointDoubleCategory.verticalCellEquiv l' l e.inv.cell ▷ p.eval ≫ β := by
  rw [changeLeft_eq_prependLeft, prependLeft_eq]

/-- Changing the right adjunction path of a right-adjoint square postcomposes by the right
component of the forward conjugate comparison. -/
@[simp]
theorem changeRight_eq (e : (rightAdjointDoubleCategory B).VerticalIso r r')
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (rightAdjointDoubleCategory B).changeRight e β =
      β ≫ q.eval ◁ rightAdjointDoubleCategory.verticalCellEquiv r r' e.hom.cell := by
  rw [changeRight_eq_appendRight, appendRight_eq]

/-- The inverse mates functor commutes with prepending a horizontal globular cell on the top. -/
theorem cellEquiv_mates_inv_map_prependTop
    (σ : (⟨p'⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p' q l r ((matesDoubleIso B).inv.map
        ((rightAdjointDoubleCategory B).prependTop σ β)) =
      ((λ_ p'.eval).inv ≫ σ.cell ≫ (ρ_ p.eval).hom) ▷ r.evalAdjunction.l ≫
        cellEquiv p q l r ((matesDoubleIso B).inv.map β) := by
  rw [mates_inv_map_prependTop, cellEquiv_prependTop, horizontalEvaluation_mates_inv_cell]
  exact congrArg (_ ≫ cellEquiv p q l r ·)
    (StrictDoubleCategory.transportIso_inv_map (leftAdjointDoubleCategory B)
      (leftAdjointDoubleCategory.mateCellEquiv B) β).symm

/-- The inverse mates functor commutes with appending a horizontal globular cell on the
bottom. -/
theorem cellEquiv_mates_inv_map_appendBottom
    (σ : (⟨q⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular c d) ⟶ ⟨q'⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q' l r ((matesDoubleIso B).inv.map
        ((rightAdjointDoubleCategory B).appendBottom σ β)) =
      cellEquiv p q l r ((matesDoubleIso B).inv.map β) ≫
        l.evalAdjunction.l ◁ ((λ_ q.eval).inv ≫ σ.cell ≫ (ρ_ q'.eval).hom) := by
  rw [mates_inv_map_appendBottom, cellEquiv_appendBottom, horizontalEvaluation_mates_inv_cell]
  exact congrArg (cellEquiv p q l r · ≫ _)
    (StrictDoubleCategory.transportIso_inv_map (leftAdjointDoubleCategory B)
      (leftAdjointDoubleCategory.mateCellEquiv B) β).symm

/-- The inverse mates functor commutes with prepending a vertical globular cell on the left,
acting by its inverse-conjugate left component. -/
theorem cellEquiv_mates_inv_map_prependLeft
    (τ : (⟨l'⟩ : (rightAdjointDoubleCategory B).VerticalGlobular a c) ⟶ ⟨l⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l' r ((matesDoubleIso B).inv.map
        ((rightAdjointDoubleCategory B).prependLeft τ β)) =
      cellEquiv p q l r ((matesDoubleIso B).inv.map β) ≫
        ((rightAdjointDoubleCategory.verticalEvaluation B a c).map τ).unop.τl ▷ q.eval := by
  rw [mates_inv_map_prependLeft, cellEquiv_prependLeft,
    rightAdjointDoubleCategory.verticalEvaluation_map_τl]
  exact congrArg (cellEquiv p q l r _ ≫ · ▷ q.eval)
    (rightAdjointDoubleCategory.verticalCellEquiv_mates_inv_map l' l τ.cell)

/-- The inverse mates functor commutes with appending a vertical globular cell on the right,
acting by its inverse-conjugate left component. -/
theorem cellEquiv_mates_inv_map_appendRight
    (τ : (⟨r⟩ : (rightAdjointDoubleCategory B).VerticalGlobular b d) ⟶ ⟨r'⟩)
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l r' ((matesDoubleIso B).inv.map
        ((rightAdjointDoubleCategory B).appendRight τ β)) =
      p.eval ◁ ((rightAdjointDoubleCategory.verticalEvaluation B b d).map τ).unop.τl ≫
        cellEquiv p q l r ((matesDoubleIso B).inv.map β) := by
  rw [mates_inv_map_appendRight, cellEquiv_appendRight,
    rightAdjointDoubleCategory.verticalEvaluation_map_τl]
  exact congrArg (p.eval ◁ · ≫ cellEquiv p q l r _)
    (rightAdjointDoubleCategory.verticalCellEquiv_mates_inv_map r r' τ.cell)

/-- Taking mates commutes with changing the top path: the inverse horizontal
comparison is whiskered on the left by the evaluated right adjoint. -/
theorem mates_map_changeTop (e : (leftAdjointDoubleCategory B).HorizontalIso p p')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).changeTop e α) =
      l.evalAdjunction.r ◁ (leftAdjointDoubleCategory.horizontalEvaluation B a b).map e.inv ≫
        (matesDoubleIso B).hom.map α := by
  rw [changeTop_eq_prependTop, mates_map_prependTop]

/-- Taking mates commutes with changing the bottom path: the forward horizontal
comparison is whiskered on the right by the evaluated right boundary's right adjoint. -/
theorem mates_map_changeBottom (e : (leftAdjointDoubleCategory B).HorizontalIso q q')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).changeBottom e α) =
      (matesDoubleIso B).hom.map α ≫
        (leftAdjointDoubleCategory.horizontalEvaluation B c d).map e.hom ▷ r.evalAdjunction.r := by
  rw [changeBottom_eq_appendBottom, mates_map_appendBottom]

/-- Changing the left adjunction path and taking mates uses the conjugate right
component of the inverse vertical comparison, including its specified unit and counit. -/
theorem mates_map_changeLeft (e : (leftAdjointDoubleCategory B).VerticalIso l l')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).changeLeft e α) =
      ((leftAdjointDoubleCategory.verticalEvaluation B a c).map e.inv).unop.τr ▷ p.eval ≫
        (matesDoubleIso B).hom.map α := by
  rw [changeLeft_eq_prependLeft, mates_map_prependLeft]

/-- Changing the right adjunction path and taking mates uses the conjugate right
component of the forward vertical comparison. -/
theorem mates_map_changeRight (e : (leftAdjointDoubleCategory B).VerticalIso r r')
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).changeRight e α) =
      (matesDoubleIso B).hom.map α ≫
        q.eval ◁ ((leftAdjointDoubleCategory.verticalEvaluation B b d).map e.hom).unop.τr := by
  rw [changeRight_eq_appendRight, mates_map_appendRight]

/-- The inverse mates functor commutes with changing the top path of a right-adjoint square. -/
theorem cellEquiv_mates_inv_map_changeTop
    (e : (rightAdjointDoubleCategory B).HorizontalIso p p')
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p' q l r
        ((matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).changeTop e β)) =
      (rightAdjointDoubleCategory.horizontalEvaluation B a b).map e.inv ▷ r.evalAdjunction.l ≫
        cellEquiv p q l r ((matesDoubleIso B).inv.map β) := by
  rw [changeTop_eq_prependTop, cellEquiv_mates_inv_map_prependTop]
  exact congrArg
    (fun σ ↦ σ ▷ r.evalAdjunction.l ≫ cellEquiv p q l r ((matesDoubleIso B).inv.map β))
    (horizontalEvaluation_map_mk e.inv).symm

/-- The inverse mates functor commutes with changing the bottom path of a right-adjoint square. -/
theorem cellEquiv_mates_inv_map_changeBottom
    (e : (rightAdjointDoubleCategory B).HorizontalIso q q')
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q' l r
        ((matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).changeBottom e β)) =
      cellEquiv p q l r ((matesDoubleIso B).inv.map β) ≫
        l.evalAdjunction.l ◁ (rightAdjointDoubleCategory.horizontalEvaluation B c d).map e.hom := by
  rw [changeBottom_eq_appendBottom, cellEquiv_mates_inv_map_appendBottom]
  exact congrArg
    (fun σ ↦ cellEquiv p q l r ((matesDoubleIso B).inv.map β) ≫ l.evalAdjunction.l ◁ σ)
    (horizontalEvaluation_map_mk e.hom).symm

/-- The inverse mates functor commutes with changing the left adjunction path of a right-adjoint
square, postcomposing by the inverse-conjugate left component. -/
theorem cellEquiv_mates_inv_map_changeLeft
    (e : (rightAdjointDoubleCategory B).VerticalIso l l')
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l' r
        ((matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).changeLeft e β)) =
      cellEquiv p q l r ((matesDoubleIso B).inv.map β) ≫
        ((rightAdjointDoubleCategory.verticalEvaluation B a c).map e.inv).unop.τl ▷ q.eval := by
  rw [changeLeft_eq_prependLeft, cellEquiv_mates_inv_map_prependLeft]

/-- The inverse mates functor commutes with changing the right adjunction path of a
right-adjoint square, precomposing by the forward-conjugate left component. -/
theorem cellEquiv_mates_inv_map_changeRight
    (e : (rightAdjointDoubleCategory B).VerticalIso r r')
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l r'
        ((matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).changeRight e β)) =
      p.eval ◁ ((rightAdjointDoubleCategory.verticalEvaluation B b d).map e.hom).unop.τl ≫
        cellEquiv p q l r ((matesDoubleIso B).inv.map β) := by
  rw [changeRight_eq_appendRight, cellEquiv_mates_inv_map_appendRight]

end TauCeti.Bicategory.rightAdjointDoubleCategory
