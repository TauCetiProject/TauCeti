/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Right.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Functor

/-!
# Horizontal and vertical globular mates

Removing the empty vertical boundaries from a horizontal globular square strips the right and
inverse left unitors on `leftAdjointDoubleCategory`, and the left and inverse right unitors on
`rightAdjointDoubleCategory`, giving a 2-cell between the evaluated horizontal paths; the
inverse equivalences reinsert those unitors. Under `matesDoubleIso`, `mateEquiv_adjunction_id`
carries one presentation directly to the other, giving an equivalence between horizontal
globular right-adjoint squares and the ambient hom-categories that commutes with mates and
horizontal pasting.

Removing the empty horizontal boundaries from a left-adjoint globular square gives a
2-cell from the right boundary's left adjoint to the left boundary's left adjoint. For a
right-adjoint globular square the resulting 2-cell points from the left boundary's right
adjoint to the right boundary's right adjoint. Taking mates relates these two components
by Mathlib's conjugate equivalence, including the unitors on both sides.

Right-adjoint vertical globular evaluation takes values in the opposite hom-category of
the bicategory of specified adjunctions. Its right component is the actual right-adjoint
cell, and its left component is the inverse conjugate. Every specified adjunction is the
evaluation of its singleton path, so evaluation is an equivalence of hom-categories. It
commutes with mates as an equality of functors. Thus the two globular presentations retain
the same conjugate pair, with both its components and the specified units and counits.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* Mathlib's mate and conjugate equivalences, by Yuma Mizuno and Joël Riou, and its
  bicategory of specified adjunctions, by Joël Riou.
-/

public section

universe w v u

namespace TauCeti.Bicategory.rightAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}

section Horizontal

/-- Strip the empty vertical boundaries from a horizontal globular right-adjoint square.
The left and right unitors identify its source `𝟙 a ≫ p.eval` with `p.eval` and its
target `q.eval ≫ 𝟙 b` with `q.eval`. -/
def horizontalCellEquiv (p q : Path a b) :
    (rightAdjointDoubleCategory B).Cell p q
        (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) b) ≃
      (p.eval ⟶ q.eval) :=
  Iso.homCongr (λ_ p.eval) (ρ_ q.eval)

/-- Removing the vertical unitors gives the underlying 2-cell in the original bicategory. -/
theorem horizontalCellEquiv_apply (p q : Path a b)
    (β : (rightAdjointDoubleCategory B).Cell p q
      (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) b)) :
    horizontalCellEquiv p q β = (λ_ p.eval).inv ≫ β ≫ (ρ_ q.eval).hom := (rfl)

/-- Reinsert the vertical unitors to form a horizontal globular right-adjoint square. -/
theorem horizontalCellEquiv_symm_apply (p q : Path a b) (σ : p.eval ⟶ q.eval) :
    (horizontalCellEquiv p q).symm σ = (λ_ p.eval).hom ≫ σ ≫ (ρ_ q.eval).inv := (rfl)

/-- Taking mates sends a horizontal globular left-adjoint cell of `σ` to the horizontal
globular right-adjoint cell of the same `σ`, via `mateEquiv_adjunction_id`. -/
@[simp]
theorem mates_map_horizontalCellEquiv_symm (p q : Path a b) (σ : p.eval ⟶ q.eval) :
    (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.horizontalCellEquiv p q).symm σ) =
      (horizontalCellEquiv p q).symm σ := by
  rw [mates_map, leftAdjointDoubleCategory.cellEquiv_horizontalCellEquiv_symm,
    horizontalCellEquiv_symm_apply]
  -- Normalize empty vertical paths to identity adjunctions before `mateEquiv_adjunction_id`.
  change mateEquiv (Bicategory.Adjunction.id a) (Bicategory.Adjunction.id b)
    ((ρ_ p.eval).hom ≫ σ ≫ (λ_ q.eval).inv) = _
  exact mateEquiv_adjunction_id σ

/-- On arbitrary horizontal paths, stripping unitors after taking mates agrees with stripping
unitors on the left-adjoint horizontal globular cell. -/
@[simp]
theorem horizontalCellEquiv_mates_map (p q : Path a b)
    (α : (leftAdjointDoubleCategory B).Cell p q
      (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) b)) :
    horizontalCellEquiv p q ((matesDoubleIso B).hom.map α) =
      leftAdjointDoubleCategory.horizontalCellEquiv p q α := by
  obtain ⟨σ, rfl⟩ := (leftAdjointDoubleCategory.horizontalCellEquiv p q).symm.surjective α
  rw [mates_map_horizontalCellEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The inverse mate recovers the same stripped ambient 2-cell. -/
@[simp]
theorem horizontalCellEquiv_mates_inv_map (p q : Path a b)
    (β : (rightAdjointDoubleCategory B).Cell p q
      (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) b)) :
    leftAdjointDoubleCategory.horizontalCellEquiv p q ((matesDoubleIso B).inv.map β) =
      horizontalCellEquiv p q β :=
  (horizontalCellEquiv_mates_map p q ((matesDoubleIso B).inv.map β)).symm.trans
    (congrArg (horizontalCellEquiv p q) (mates_map_inv_map β))

/-- The inverse mate sends a horizontal globular right-adjoint cell of `σ` back to the
horizontal globular left-adjoint cell of `σ`. -/
@[simp]
theorem mates_inv_map_horizontalCellEquiv_symm (p q : Path a b) (σ : p.eval ⟶ q.eval) :
    (matesDoubleIso B).inv.map ((horizontalCellEquiv p q).symm σ) =
      (leftAdjointDoubleCategory.horizontalCellEquiv p q).symm σ :=
  (congrArg (matesDoubleIso B).inv.map
    (mates_map_horizontalCellEquiv_symm p q σ)).symm.trans (mates_inv_map_map _)

/-- The vertical identity square strips to the identity 2-cell. -/
-- Not `@[simp]`: `rightAdjointDoubleCategory.vId` simplifies the LHS.
theorem horizontalCellEquiv_vId (p : Path a b) :
    horizontalCellEquiv p p ((rightAdjointDoubleCategory B).vId p) = 𝟙 p.eval := by
  rw [← (horizontalCellEquiv p p).eq_symm_apply, horizontalCellEquiv_symm_apply,
    vId, Category.id_comp]

/-- Horizontal pasting of horizontal globular right-adjoint squares evaluates to horizontal
composition of the stripped 2-cells, conjugated by `Path.evalComp`. -/
theorem horizontalCellEquiv_hComp {a b c : B} {p q : Path a b} {p' q' : Path b c}
    (α : (rightAdjointDoubleCategory B).Cell p q
      (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) b))
    (β : (rightAdjointDoubleCategory B).Cell p' q'
      (@Path.nil B (adjunctionQuiver B) b) (@Path.nil B (adjunctionQuiver B) c)) :
    horizontalCellEquiv (p.comp p') (q.comp q')
        ((rightAdjointDoubleCategory B).hComp α β) =
      (Path.evalComp p p').hom ≫
        horizontalCellEquiv p q α ▷ p'.eval ≫
          q.eval ◁ horizontalCellEquiv p' q' β ≫
            (Path.evalComp q q').inv := by
  have hm : (matesDoubleIso B).inv.map ((rightAdjointDoubleCategory B).hComp α β) =
      (leftAdjointDoubleCategory B).hComp ((matesDoubleIso B).inv.map α)
        ((matesDoubleIso B).inv.map β) :=
    eq_of_heq ((heq_of_eq ((matesDoubleIso B).inv.map_hComp α β)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..))
  have hl := leftAdjointDoubleCategory.horizontalCellEquiv_hComp
    ((matesDoubleIso B).inv.map α) ((matesDoubleIso B).inv.map β)
  exact (horizontalCellEquiv_mates_inv_map (p.comp p') (q.comp q')
      ((rightAdjointDoubleCategory B).hComp α β)).symm.trans
    ((congrArg (leftAdjointDoubleCategory.horizontalCellEquiv (p.comp p') (q.comp q')) hm).trans
      (hl.trans (by
        congr 2
        · exact congrArg (· ▷ p'.eval) (horizontalCellEquiv_mates_inv_map p q α)
        · congr 1
          exact congrArg (q.eval ◁ ·) (horizontalCellEquiv_mates_inv_map p' q' β))))

variable (B)

/-- Evaluate horizontal globular right-adjoint squares as genuine ambient 2-cells between
evaluated paths. Its body is exposed because `p.edge.eval` indexes the mapped 2-cells. -/
@[expose]
def horizontalEvaluation (a b : B) :
    (rightAdjointDoubleCategory B).HorizontalGlobular a b ⥤ (a ⟶ b) :=
  (matesDoubleIso B).inv.horizontalGlobularFunctor a b ⋙
    leftAdjointDoubleCategory.horizontalEvaluation B a b

variable {B}

@[simp]
theorem horizontalEvaluation_obj (p : (rightAdjointDoubleCategory B).HorizontalGlobular a b) :
    (horizontalEvaluation B a b).obj p = p.edge.eval := (rfl)

/-- Horizontal globular evaluation strips the left and right vertical unitors. -/
theorem horizontalEvaluation_map {p q : (rightAdjointDoubleCategory B).HorizontalGlobular a b}
    (β : p ⟶ q) :
    (horizontalEvaluation B a b).map β = horizontalCellEquiv p.edge q.edge β.cell :=
  (leftAdjointDoubleCategory.horizontalEvaluation_map_eq_horizontalCellEquiv
    (((matesDoubleIso B).inv.horizontalGlobularFunctor a b).map β)).trans
    (horizontalCellEquiv_mates_inv_map p.edge q.edge β.cell)

/-- The underlying cell of any horizontal globular morphism in `rightAdjointDoubleCategory`
is its horizontal evaluation flanked by the left and inverse right unitors. -/
theorem horizontalGlobular_cell
    {p q : (rightAdjointDoubleCategory B).HorizontalGlobular a b} (β : p ⟶ q) :
    β.cell =
      (λ_ p.edge.eval).hom ≫ (horizontalEvaluation B a b).map β ≫ (ρ_ q.edge.eval).inv := by
  rw [← (horizontalCellEquiv p.edge q.edge).symm_apply_apply β.cell,
    horizontalCellEquiv_symm_apply]
  exact congrArg (fun σ ↦ (λ_ p.edge.eval).hom ≫ σ ≫ (ρ_ q.edge.eval).inv)
    (horizontalEvaluation_map β).symm

variable (B)

/-- Every ambient 2-cell between evaluated paths arises uniquely from a horizontal globular
right-adjoint square. -/
def fullyFaithfulHorizontalEvaluation (a b : B) :
    (horizontalEvaluation B a b).FullyFaithful where
  preimage {p q} σ := ⟨(horizontalCellEquiv p.edge q.edge).symm σ⟩
  map_preimage {p q} σ := by
    rw [horizontalEvaluation_map]
    exact (horizontalCellEquiv p.edge q.edge).apply_symm_apply σ
  preimage_map β := by
    apply HorizontalGlobular.hom_ext
    rw [horizontalEvaluation_map]
    exact (horizontalCellEquiv _ _).symm_apply_apply β.cell

/-- The preimage under `fullyFaithfulHorizontalEvaluation` inserts the vertical unitors. -/
@[simp]
theorem fullyFaithfulHorizontalEvaluation_preimage_cell
    {p q : (rightAdjointDoubleCategory B).HorizontalGlobular a b}
    (σ : (horizontalEvaluation B a b).obj p ⟶ (horizontalEvaluation B a b).obj q) :
    ((fullyFaithfulHorizontalEvaluation B a b).preimage σ).cell =
      (horizontalCellEquiv p.edge q.edge).symm σ := (rfl)

instance (a b : B) : (horizontalEvaluation B a b).Full :=
  (fullyFaithfulHorizontalEvaluation B a b).full

instance (a b : B) : (horizontalEvaluation B a b).Faithful :=
  (fullyFaithfulHorizontalEvaluation B a b).faithful

instance (a b : B) : (horizontalEvaluation B a b).EssSurj where
  mem_essImage f := ⟨⟨f.toPath⟩, ⟨Iso.refl f⟩⟩

/-- Horizontal globular right-adjoint squares are equivalent to the ambient hom-category. -/
instance (a b : B) : (horizontalEvaluation B a b).IsEquivalence where

/-- Evaluating the mate of a horizontal globular left-adjoint morphism agrees with left-adjoint
horizontal evaluation. -/
@[simp]
theorem horizontalEvaluation_mates_map {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b} (α : p ⟶ q) :
    (horizontalEvaluation B a b).map
        (((matesDoubleIso B).hom.horizontalGlobularFunctor a b).map α) =
      (leftAdjointDoubleCategory.horizontalEvaluation B a b).map α :=
  (horizontalEvaluation_map _).trans
    ((horizontalCellEquiv_mates_map p.edge q.edge α.cell).trans
      (leftAdjointDoubleCategory.horizontalEvaluation_map_eq_horizontalCellEquiv α).symm)

/-- Taking mates followed by right-adjoint horizontal evaluation agrees with left-adjoint
horizontal evaluation as an equality of functors. -/
@[simp]
theorem mates_horizontalEvaluation (a b : B) :
    (matesDoubleIso B).hom.horizontalGlobularFunctor a b ⋙ horizontalEvaluation B a b =
      leftAdjointDoubleCategory.horizontalEvaluation B a b := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro p q α
  -- `(matesDoubleIso B).hom` fixes objects definitionally (`transportIso` is not reducible).
  erw [Functor.comp_map, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact horizontalEvaluation_mates_map α

variable {B}

/-- If `β` has cell heterogeneously equal to the mate of a left-adjoint horizontal globular
morphism `α` along equal boundary paths, then their horizontal evaluations are heterogeneously
equal. -/
theorem horizontalEvaluation_map_heq_of_mates_map_cell_heq
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b}
    {p' q' : (rightAdjointDoubleCategory B).HorizontalGlobular a b}
    (hp : p.edge = p'.edge) (hq : q.edge = q'.edge)
    {α : p ⟶ q} {β : p' ⟶ q'}
    (h : (matesDoubleIso B).hom.map α.cell ≍ β.cell) :
    (horizontalEvaluation B a b).map β ≍
      (leftAdjointDoubleCategory.horizontalEvaluation B a b).map α := by
  cases p; cases q; cases p'; cases q'
  dsimp only at hp hq
  subst hp hq
  have hm : ((matesDoubleIso B).hom.horizontalGlobularFunctor a b).map α = β :=
    HorizontalGlobular.hom_ext (eq_of_heq h)
  refine heq_of_eq ?_
  rw [← hm]
  -- `(matesDoubleIso B).hom` fixes objects definitionally (`transportIso` is not reducible).
  erw [horizontalEvaluation_mates_map]

/-- Right-adjoint horizontal globular evaluation preserves pasting along `hCompFunctor`,
conjugated by `Path.evalComp`. -/
theorem horizontalEvaluation_hComp {a b c : B}
    {p q : (rightAdjointDoubleCategory B).HorizontalGlobular a b}
    {p' q' : (rightAdjointDoubleCategory B).HorizontalGlobular b c}
    (α : p ⟶ q) (β : p' ⟶ q') :
    (horizontalEvaluation B a c).map
        ((rightAdjointDoubleCategory B).hCompFunctor.map (Prod.mkHom α β)) =
      (Path.evalComp p.edge p'.edge).hom ≫
        (horizontalEvaluation B a b).map α ▷ p'.edge.eval ≫
          q.edge.eval ◁ (horizontalEvaluation B b c).map β ≫
            (Path.evalComp q.edge q'.edge).inv := by
  rw [horizontalEvaluation_map, horizontalEvaluation_map, horizontalEvaluation_map,
    hCompFunctor_map_cell]
  exact horizontalCellEquiv_hComp α.cell β.cell

/-- Right-adjoint horizontal globular evaluation preserves right whiskering by a path. -/
theorem horizontalEvaluation_hWhiskerRight {a b c : B}
    {p q : (rightAdjointDoubleCategory B).HorizontalGlobular a b}
    (α : p ⟶ q) (r : Path b c) :
    (horizontalEvaluation B a c).map (((rightAdjointDoubleCategory B).hWhiskerRight r).map α) =
      Path.whiskerRightEval ((horizontalEvaluation B a b).map α) r := by
  rw [horizontalEvaluation_map, horizontalEvaluation_map, hWhiskerRight_map_cell]
  refine (horizontalCellEquiv_hComp α.cell ((rightAdjointDoubleCategory B).vId r)).trans ?_
  rw [horizontalCellEquiv_vId, whiskerLeft_id, Category.id_comp]
  exact (Path.whiskerRightEval_def _ r).symm

/-- Right-adjoint horizontal globular evaluation preserves left whiskering by a path. -/
theorem horizontalEvaluation_hWhiskerLeft {a b c : B} (p : Path a b)
    {q r : (rightAdjointDoubleCategory B).HorizontalGlobular b c} (α : q ⟶ r) :
    (horizontalEvaluation B a c).map (((rightAdjointDoubleCategory B).hWhiskerLeft p).map α) =
      Path.whiskerLeftEval p ((horizontalEvaluation B b c).map α) := by
  rw [horizontalEvaluation_map, horizontalEvaluation_map, hWhiskerLeft_map_cell]
  refine (horizontalCellEquiv_hComp ((rightAdjointDoubleCategory B).vId p) α.cell).trans ?_
  rw [horizontalCellEquiv_vId, id_whiskerRight, Category.id_comp]
  exact (Path.whiskerLeftEval_def p _).symm

/-- Taking mates preserves horizontal pasting of horizontal globular cells. -/
theorem mates_horizontalGlobularFunctor_map_hCompHom {a b c : B}
    {p p' : Path a b} {q q' : Path b c}
    (σp : (⟨p⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σq : (⟨q⟩ : (leftAdjointDoubleCategory B).HorizontalGlobular b c) ⟶ ⟨q'⟩) :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a c).map
        ((leftAdjointDoubleCategory B).hCompHom σp σq) =
      (rightAdjointDoubleCategory B).hCompHom
        (((matesDoubleIso B).hom.horizontalGlobularFunctor a b).map σp)
        (((matesDoubleIso B).hom.horizontalGlobularFunctor b c).map σq) :=
  eq_of_heq ((matesDoubleIso B).hom.horizontalGlobularFunctor_map_hCompHom_heq σp σq)

/-- Taking mates preserves horizontal pasting of horizontal globular isomorphisms. -/
theorem mates_horizontalGlobularFunctor_mapIso_hCompIso {a b c : B}
    {p p' : Path a b} {q q' : Path b c}
    (ep : (leftAdjointDoubleCategory B).HorizontalIso p p')
    (eq : (leftAdjointDoubleCategory B).HorizontalIso q q') :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a c).mapIso
        ((leftAdjointDoubleCategory B).hCompIso ep eq) =
      (rightAdjointDoubleCategory B).hCompIso
        (((matesDoubleIso B).hom.horizontalGlobularFunctor a b).mapIso ep)
        (((matesDoubleIso B).hom.horizontalGlobularFunctor b c).mapIso eq) := by
  apply Iso.ext
  -- `hCompIso` and `horizontalGlobularFunctor` wrap `hCompHom` and `hMap` across `mateCellEquiv`.
  erw [Functor.mapIso_hom, StrictDoubleCategory.hCompIso_hom, StrictDoubleCategory.hCompIso_hom]
  exact mates_horizontalGlobularFunctor_map_hCompHom ep.hom eq.hom

/-- Applying the inverse mates functor after the forward one recovers every left-adjoint
horizontal globular morphism. -/
@[simp]
theorem mates_inv_horizontalGlobularFunctor_map_hom {a b : B}
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b} (σ : p ⟶ q) :
    ((matesDoubleIso B).inv.horizontalGlobularFunctor a b).map
        (((matesDoubleIso B).hom.horizontalGlobularFunctor a b).map σ) = σ :=
  eq_of_heq (StrictDoubleFunctor.horizontalGlobularFunctor_map_cancel_heq
    (matesDoubleIso B).hom (matesDoubleIso B).inv (matesDoubleIso B).hom_inv_id σ)

/-- Applying the forward mates functor after the inverse one recovers every right-adjoint
horizontal globular morphism. -/
@[simp]
theorem mates_hom_horizontalGlobularFunctor_map_inv {a b : B}
    {p q : (rightAdjointDoubleCategory B).HorizontalGlobular a b} (σ : p ⟶ q) :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a b).map
        (((matesDoubleIso B).inv.horizontalGlobularFunctor a b).map σ) = σ :=
  eq_of_heq (StrictDoubleFunctor.horizontalGlobularFunctor_map_cancel_heq
    (matesDoubleIso B).inv (matesDoubleIso B).hom (matesDoubleIso B).inv_hom_id σ)

/-- Applying the inverse mates functor after the forward one recovers every left-adjoint
horizontal globular isomorphism. -/
@[simp]
theorem mates_inv_horizontalGlobularFunctor_mapIso_hom {a b : B}
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b} (e : p ≅ q) :
    ((matesDoubleIso B).inv.horizontalGlobularFunctor a b).mapIso
        (((matesDoubleIso B).hom.horizontalGlobularFunctor a b).mapIso e) = e :=
  Iso.ext (mates_inv_horizontalGlobularFunctor_map_hom e.hom)

/-- Applying the forward mates functor after the inverse one recovers every right-adjoint
horizontal globular isomorphism. -/
@[simp]
theorem mates_hom_horizontalGlobularFunctor_mapIso_inv {a b : B}
    {p q : (rightAdjointDoubleCategory B).HorizontalGlobular a b} (e : p ≅ q) :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a b).mapIso
        (((matesDoubleIso B).inv.horizontalGlobularFunctor a b).mapIso e) = e :=
  Iso.ext (mates_hom_horizontalGlobularFunctor_map_inv e.hom)

end Horizontal

section Vertical

/-- Remove the horizontal unitors from a right-adjoint vertical globular square. Unlike
the left component, its right component points from the left boundary to the right one. -/
def verticalCellEquiv (l r : @Path B (adjunctionQuiver B) a b) :
    (rightAdjointDoubleCategory B).Cell Path.nil Path.nil l r ≃
      (l.evalAdjunction.r ⟶ r.evalAdjunction.r) :=
  Iso.homCongr (ρ_ l.evalAdjunction.r) (λ_ r.evalAdjunction.r)

/-- The right component is obtained by removing the right and left unitors, in that order. -/
theorem verticalCellEquiv_apply (l r : @Path B (adjunctionQuiver B) a b)
    (β : (rightAdjointDoubleCategory B).Cell Path.nil Path.nil l r) :
    verticalCellEquiv l r β =
      (ρ_ l.evalAdjunction.r).inv ≫ β ≫ (λ_ r.evalAdjunction.r).hom := (rfl)

/-- Reinsert the unitors to recover the right-adjoint globular square. -/
theorem verticalCellEquiv_symm_apply (l r : @Path B (adjunctionQuiver B) a b)
    (τ : l.evalAdjunction.r ⟶ r.evalAdjunction.r) :
    (verticalCellEquiv l r).symm τ =
      (ρ_ l.evalAdjunction.r).hom ≫ τ ≫ (λ_ r.evalAdjunction.r).inv := (rfl)

/-- On arbitrary vertical paths, the right component of the mate is the conjugate of the
reversed left component. No strictness or nonempty-path assumption is needed. -/
@[simp]
theorem verticalCellEquiv_mates_map (l r : @Path B (adjunctionQuiver B) a b)
    (α : (leftAdjointDoubleCategory B).Cell Path.nil Path.nil l r) :
    verticalCellEquiv l r ((matesDoubleIso B).hom.map α) =
      conjugateEquiv l.evalAdjunction.adj r.evalAdjunction.adj
        (leftAdjointDoubleCategory.verticalCellEquiv l r α) := by
  obtain ⟨τ, rfl⟩ := (leftAdjointDoubleCategory.verticalCellEquiv l r).symm.surjective α
  erw [verticalCellEquiv_apply, mates_map,
    leftAdjointDoubleCategory.cellEquiv_verticalCellEquiv_symm,
    Equiv.apply_symm_apply, conjugateEquiv_apply]
  rfl

/-- The inverse mate recovers the reversed left component by inverse conjugation. -/
@[simp]
theorem verticalCellEquiv_mates_inv_map (l r : @Path B (adjunctionQuiver B) a b)
    (β : (rightAdjointDoubleCategory B).Cell Path.nil Path.nil l r) :
    leftAdjointDoubleCategory.verticalCellEquiv l r ((matesDoubleIso B).inv.map β) =
      (conjugateEquiv l.evalAdjunction.adj r.evalAdjunction.adj).symm
        (verticalCellEquiv l r β) := by
  apply (conjugateEquiv l.evalAdjunction.adj r.evalAdjunction.adj).injective
  erw [← verticalCellEquiv_mates_map, mates_map_inv_map, Equiv.apply_symm_apply]

variable (B)

/-- Evaluate right-adjoint vertical globular squares as reversed conjugate pairs. The
inverse mates functor supplies the left component; its conjugate is the original right
component. The body is exposed because the evaluated adjunctions index mapped cells. -/
@[expose]
def verticalEvaluation (a b : B) :
    (rightAdjointDoubleCategory B).VerticalGlobular a b ⥤
      ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)ᵒᵖ :=
  (matesDoubleIso B).inv.verticalGlobularFunctor a b ⋙
    leftAdjointDoubleCategory.verticalEvaluation B a b

variable {B}

@[simp]
theorem verticalEvaluation_obj (l : (rightAdjointDoubleCategory B).VerticalGlobular a b) :
    (verticalEvaluation B a b).obj l = Opposite.op l.edge.evalAdjunction := (rfl)

/-- The evaluated left component is the inverse conjugate of the actual right component. -/
@[simp]
theorem verticalEvaluation_map_τl {l r : (rightAdjointDoubleCategory B).VerticalGlobular a b}
    (β : l ⟶ r) :
    ((verticalEvaluation B a b).map β).unop.τl =
      (conjugateEquiv l.edge.evalAdjunction.adj r.edge.evalAdjunction.adj).symm
        (verticalCellEquiv l.edge r.edge β.cell) := by
  dsimp only [verticalEvaluation]
  erw [Functor.comp_map]
  erw [leftAdjointDoubleCategory.verticalEvaluation_map_τl,
    VerticalGlobular.homEquiv_apply, StrictDoubleFunctor.verticalGlobularFunctor_map_cell]
  exact verticalCellEquiv_mates_inv_map l.edge r.edge β.cell

/-- The right component is the right-adjoint square with its unitors removed. -/
@[simp]
theorem verticalEvaluation_map_τr {l r : (rightAdjointDoubleCategory B).VerticalGlobular a b}
    (β : l ⟶ r) :
    ((verticalEvaluation B a b).map β).unop.τr =
      verticalCellEquiv l.edge r.edge β.cell := by
  erw [← Adj.Hom₂.conjugateEquiv_τl, verticalEvaluation_map_τl, Equiv.apply_symm_apply]

/-- The underlying cell of any vertical globular morphism in `rightAdjointDoubleCategory`
is the right component of its vertical evaluation flanked by the right and inverse left
unitors. -/
theorem verticalGlobular_cell
    {l r : (rightAdjointDoubleCategory B).VerticalGlobular a b} (β : l ⟶ r) :
    β.cell =
      (ρ_ l.edge.evalAdjunction.r).hom ≫
        ((verticalEvaluation B a b).map β).unop.τr ≫
        (λ_ r.edge.evalAdjunction.r).inv :=
  ((verticalCellEquiv l.edge r.edge).symm_apply_apply β.cell).symm.trans
    (congrArg (verticalCellEquiv l.edge r.edge).symm (verticalEvaluation_map_τr β).symm)

/-- If vertical evaluation agrees with a morphism `φ` up to endpoint equality transports, the
underlying right-adjoint cell is `φ.unop.τr` flanked by the induced right-adjoint equality
transports and the vertical globular unitors. -/
theorem verticalGlobular_cell_eq_of_verticalEvaluation_eq
    {l r : @Path B (adjunctionQuiver B) a b}
    (β : (⟨l⟩ : (rightAdjointDoubleCategory B).VerticalGlobular a b) ⟶ ⟨r⟩)
    {f₂ g₂ : (⟨a⟩ : Adj B) ⟶ ⟨b⟩}
    (hf : l.evalAdjunction = f₂) (hg : r.evalAdjunction = g₂)
    (φ : Opposite.op f₂ ⟶ Opposite.op g₂)
    (h : (verticalEvaluation B a b).map β =
      eqToHom (congrArg Opposite.op hf) ≫ φ ≫ eqToHom (congrArg Opposite.op hg.symm)) :
    β.cell =
      (ρ_ l.evalAdjunction.r).hom ≫
        (eqToHom (congrArg Adj.Hom.r hf) ≫ φ.unop.τr ≫
          eqToHom (congrArg Adj.Hom.r hg.symm)) ≫
        (λ_ r.evalAdjunction.r).inv := by
  subst hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact (verticalGlobular_cell β).trans
    (congrArg (fun τ ↦ (ρ_ l.evalAdjunction.r).hom ≫ τ.unop.τr ≫ (λ_ r.evalAdjunction.r).inv) h)

variable (B)

/-- Every conjugate pair between the evaluated adjunctions is represented by a unique
right-adjoint vertical globular square. -/
def fullyFaithfulVerticalEvaluation (a b : B) :
    (verticalEvaluation B a b).FullyFaithful where
  preimage {l r} φ := ⟨(verticalCellEquiv l.edge r.edge).symm φ.unop.τr⟩
  map_preimage φ := by
    apply Quiver.Hom.unop_inj
    apply Adj.hom₂_ext
    erw [verticalEvaluation_map_τl]
    dsimp only [HorizontalGlobular.Hom.cell]
    erw [Equiv.apply_symm_apply]
    exact φ.unop.conjugateEquiv_symm_τr
  preimage_map β := by
    apply HorizontalGlobular.hom_ext
    erw [verticalEvaluation_map_τr]
    exact (verticalCellEquiv _ _).symm_apply_apply β.cell

/-- The inverse on conjugate pairs inserts the unitors around their right component. -/
@[simp]
theorem fullyFaithfulVerticalEvaluation_preimage_cell
    {l r : (rightAdjointDoubleCategory B).VerticalGlobular a b}
    (φ : (verticalEvaluation B a b).obj l ⟶ (verticalEvaluation B a b).obj r) :
    ((fullyFaithfulVerticalEvaluation B a b).preimage φ).cell =
      (verticalCellEquiv l.edge r.edge).symm φ.unop.τr := (rfl)

instance (a b : B) : (verticalEvaluation B a b).Full :=
  (fullyFaithfulVerticalEvaluation B a b).full

instance (a b : B) : (verticalEvaluation B a b).Faithful :=
  (fullyFaithfulVerticalEvaluation B a b).faithful

/-- Singleton paths supply every fully specified adjunction in the target hom-category. -/
instance (a b : B) : (verticalEvaluation B a b).EssSurj where
  mem_essImage F := ⟨⟨@Quiver.Hom.toPath B (adjunctionQuiver B) a b F.unop⟩,
    ⟨Iso.refl F⟩⟩

/-- Vertical globular right-adjoint squares present the opposite hom-categories of the
bicategory of specified adjunctions, with their full units and counits retained. -/
instance (a b : B) : (verticalEvaluation B a b).IsEquivalence where

/-- Taking mates preserves the full conjugate pair, not just one of its components. -/
@[simp]
theorem mates_verticalEvaluation (a b : B) :
    (matesDoubleIso B).hom.verticalGlobularFunctor a b ⋙ verticalEvaluation B a b =
      leftAdjointDoubleCategory.verticalEvaluation B a b := by
  dsimp only [verticalEvaluation]
  have h : ((matesDoubleIso B).hom.comp (matesDoubleIso B).inv).verticalGlobularFunctor a b =
      (StrictDoubleFunctor.id (leftAdjointDoubleCategory B)).verticalGlobularFunctor a b :=
    eq_of_heq (congr_arg_heq (fun F ↦ F.verticalGlobularFunctor a b)
      (matesDoubleIso B).hom_inv_id)
  -- `(matesDoubleIso B).hom` and `.inv` fix objects definitionally
  -- (`transportIso` is not reducible).
  erw [← Functor.assoc, ← StrictDoubleFunctor.comp_verticalGlobularFunctor, h,
    StrictDoubleFunctor.id_verticalGlobularFunctor, Functor.id_comp]

/-- Evaluating the mate of a vertical globular left-adjoint morphism agrees with left-adjoint
vertical evaluation as full conjugate pairs. -/
@[simp]
theorem verticalEvaluation_mates_map {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
    {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b} (α : l ⟶ r) :
    (verticalEvaluation B a b).map
        (((matesDoubleIso B).hom.verticalGlobularFunctor a b).map α) =
      (leftAdjointDoubleCategory.verticalEvaluation B a b).map α := by
  -- `(matesDoubleIso B).hom` fixes objects definitionally (`transportIso` is not reducible).
  erw [← Functor.comp_map]
  exact eq_of_heq (congr_arg_heq (fun F ↦ F.map α) (mates_verticalEvaluation B a b))

variable {B} in
/-- If `β` has cell heterogeneously equal to the mate of a left-adjoint vertical globular
morphism `α` along equal boundary paths, then their vertical evaluations are heterogeneously
equal. -/
theorem verticalEvaluation_map_heq_of_mates_map_cell_heq
    {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b}
    {l' r' : (rightAdjointDoubleCategory B).VerticalGlobular a b}
    (hl : l.edge = l'.edge) (hr : r.edge = r'.edge)
    {α : l ⟶ r} {β : l' ⟶ r'}
    (h : (matesDoubleIso B).hom.map α.cell ≍ β.cell) :
    (verticalEvaluation B a b).map β ≍
      (leftAdjointDoubleCategory.verticalEvaluation B a b).map α := by
  cases l; cases r; cases l'; cases r'
  dsimp only at hl hr
  subst hl hr
  have hm : ((matesDoubleIso B).hom.verticalGlobularFunctor a b).map α = β :=
    HorizontalGlobular.hom_ext (eq_of_heq h)
  refine heq_of_eq ?_
  rw [← hm]
  -- `(matesDoubleIso B).hom` fixes objects definitionally (`transportIso` is not reducible).
  erw [verticalEvaluation_mates_map]

variable {B}

/-- Taking mates preserves vertical pasting of vertical globular cells. -/
theorem mates_verticalGlobularFunctor_map_hCompHom {a b c : B}
    {l l' : @Path B (adjunctionQuiver B) a b}
    {r r' : @Path B (adjunctionQuiver B) b c}
    (τl : (⟨l⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a b) ⟶ ⟨l'⟩)
    (τr : (⟨r⟩ : (leftAdjointDoubleCategory B).VerticalGlobular b c) ⟶ ⟨r'⟩) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a c).map
        ((leftAdjointDoubleCategory B).transpose.hCompHom τl τr) =
      (rightAdjointDoubleCategory B).transpose.hCompHom
        (((matesDoubleIso B).hom.verticalGlobularFunctor a b).map τl)
        (((matesDoubleIso B).hom.verticalGlobularFunctor b c).map τr) :=
  eq_of_heq ((matesDoubleIso B).hom.verticalGlobularFunctor_map_hCompHom_heq τl τr)

/-- Taking mates preserves vertical pasting of vertical globular isomorphisms. -/
theorem mates_verticalGlobularFunctor_mapIso_hCompIso {a b c : B}
    {l l' : @Path B (adjunctionQuiver B) a b}
    {r r' : @Path B (adjunctionQuiver B) b c}
    (el : (leftAdjointDoubleCategory B).VerticalIso l l')
    (er : (leftAdjointDoubleCategory B).VerticalIso r r') :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a c).mapIso
        ((leftAdjointDoubleCategory B).transpose.hCompIso el er) =
      (rightAdjointDoubleCategory B).transpose.hCompIso
        (((matesDoubleIso B).hom.verticalGlobularFunctor a b).mapIso el)
        (((matesDoubleIso B).hom.verticalGlobularFunctor b c).mapIso er) := by
  apply Iso.ext
  -- `hCompIso` and `verticalGlobularFunctor` wrap `hCompHom` and `vMap` across `mateCellEquiv`.
  erw [Functor.mapIso_hom, StrictDoubleCategory.hCompIso_hom, StrictDoubleCategory.hCompIso_hom]
  exact mates_verticalGlobularFunctor_map_hCompHom el.hom er.hom

/-- Applying the inverse mates functor after the forward one recovers every left-adjoint
vertical globular morphism. -/
@[simp]
theorem mates_inv_verticalGlobularFunctor_map_hom {a b : B}
    {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b} (τ : l ⟶ r) :
    ((matesDoubleIso B).inv.verticalGlobularFunctor a b).map
        (((matesDoubleIso B).hom.verticalGlobularFunctor a b).map τ) = τ :=
  eq_of_heq (StrictDoubleFunctor.verticalGlobularFunctor_map_cancel_heq
    (matesDoubleIso B).hom (matesDoubleIso B).inv (matesDoubleIso B).hom_inv_id τ)

/-- Applying the forward mates functor after the inverse one recovers every right-adjoint
vertical globular morphism. -/
@[simp]
theorem mates_hom_verticalGlobularFunctor_map_inv {a b : B}
    {l r : (rightAdjointDoubleCategory B).VerticalGlobular a b} (τ : l ⟶ r) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a b).map
        (((matesDoubleIso B).inv.verticalGlobularFunctor a b).map τ) = τ :=
  eq_of_heq (StrictDoubleFunctor.verticalGlobularFunctor_map_cancel_heq
    (matesDoubleIso B).inv (matesDoubleIso B).hom (matesDoubleIso B).inv_hom_id τ)

/-- Applying the inverse mates functor after the forward one recovers every left-adjoint
vertical globular isomorphism. -/
@[simp]
theorem mates_inv_verticalGlobularFunctor_mapIso_hom {a b : B}
    {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b} (e : l ≅ r) :
    ((matesDoubleIso B).inv.verticalGlobularFunctor a b).mapIso
        (((matesDoubleIso B).hom.verticalGlobularFunctor a b).mapIso e) = e :=
  Iso.ext (mates_inv_verticalGlobularFunctor_map_hom e.hom)

/-- Applying the forward mates functor after the inverse one recovers every right-adjoint
vertical globular isomorphism. -/
@[simp]
theorem mates_hom_verticalGlobularFunctor_mapIso_inv {a b : B}
    {l r : (rightAdjointDoubleCategory B).VerticalGlobular a b} (e : l ≅ r) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a b).mapIso
        (((matesDoubleIso B).inv.verticalGlobularFunctor a b).mapIso e) = e :=
  Iso.ext (mates_hom_verticalGlobularFunctor_map_inv e.hom)

end Vertical

end TauCeti.Bicategory.rightAdjointDoubleCategory
