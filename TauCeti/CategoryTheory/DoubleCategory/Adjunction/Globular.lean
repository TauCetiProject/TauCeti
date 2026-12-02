/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Right.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Functor

/-!
# Vertical globular mates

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
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro l r α
  erw [Functor.comp_map, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unop_inj
  apply Adj.hom₂_ext
  erw [verticalEvaluation_map_τl, StrictDoubleFunctor.verticalGlobularFunctor_map_cell,
    verticalCellEquiv_mates_map, Equiv.symm_apply_apply,
    leftAdjointDoubleCategory.verticalEvaluation_map_τl,
    VerticalGlobular.homEquiv_apply]
  -- Compute the globular object wrappers before comparing their boundary-indexed cells.
  dsimp only [StrictDoubleFunctor.verticalGlobularFunctor,
    StrictDoubleFunctor.horizontalGlobularFunctor, StrictDoubleFunctor.transpose]
  rfl

end TauCeti.Bicategory.rightAdjointDoubleCategory
