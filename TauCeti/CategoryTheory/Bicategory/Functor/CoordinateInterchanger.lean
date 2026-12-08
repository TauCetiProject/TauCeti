/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Interchanging coordinate arrows under a pseudofunctor

A pseudofunctor on a product of bicategories compares the two orders of applying
one arrow from each factor. The comparison uses both compositors and the source
unitors. No source or target strictness is required. Its direction agrees with
the left-then-right to right-then-left tensorator convention.

This is the general comparison underlying recovery of a Gray-monoid tensorator
from a cubical tensor pseudofunctor. Cubical normalization and monoidal object
coherence are additional properties; they are not assumed or inferred here.

## References

* C. Schommer-Pries, The classification of two-dimensional extended topological
  field theories, arXiv:1112.1000v2, Definition 2.26.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- Exchange the second-coordinate arrow followed by the first-coordinate arrow
for the opposite order, retaining the two source unitor comparisons. -/
@[simps! hom inv]
def coordinateInterchanger (F : Pseudofunctor (B × D) C)
    {a b : B} {c d : D} (f : a ⟶ b) (g : c ⟶ d) :
    F.map ((Bicategory.Prod.sectR a D).map g) ≫ F.map ((Bicategory.Prod.sectL B d).map f) ≅
      F.map ((Bicategory.Prod.sectL B c).map f) ≫ F.map ((Bicategory.Prod.sectR b D).map g) :=
  (F.mapComp ((Bicategory.Prod.sectR a D).map g) ((Bicategory.Prod.sectL B d).map f)).symm ≪≫
    F.map₂Iso (Iso.prod (λ_ f) (ρ_ g) ≪≫ (Iso.prod (ρ_ f) (λ_ g)).symm) ≪≫
      F.mapComp ((Bicategory.Prod.sectL B c).map f) ((Bicategory.Prod.sectR b D).map g)

/-- Naturality of coordinate interchange in the first factor's 2-cell. -/
@[reassoc]
theorem coordinateInterchanger_naturality_left (F : Pseudofunctor (B × D) C)
    {a b : B} {c d : D} {f f' : a ⟶ b} (η : f ⟶ f') (g : c ⟶ d) :
    (F.coordinateInterchanger f g).hom ≫
        F.map₂ ((Bicategory.Prod.sectL B c).map₂ η) ▷ F.map ((Bicategory.Prod.sectR b D).map g) =
      F.map ((Bicategory.Prod.sectR a D).map g) ◁ F.map₂ ((Bicategory.Prod.sectL B d).map₂ η) ≫
        (F.coordinateInterchanger f' g).hom := by
  unfold coordinateInterchanger
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  apply (cancel_epi (F.mapComp ((Bicategory.Prod.sectR a D).map g) ((Bicategory.Prod.sectL B d).map f)).hom).1
  apply (cancel_mono (F.mapComp ((Bicategory.Prod.sectL B c).map f') ((Bicategory.Prod.sectR b D).map g)).inv).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id, Category.id_comp]
  rw [← F.map₂_whisker_right, ← F.map₂_whisker_left,
    ← F.map₂_comp, ← F.map₂_comp]
  congr 1
  apply Prod.ext <;>
    simp [Category.assoc, rightUnitor_inv_naturality, leftUnitor_naturality_assoc]

/-- Naturality of coordinate interchange in the second factor's 2-cell. -/
@[reassoc]
theorem coordinateInterchanger_naturality_right (F : Pseudofunctor (B × D) C)
    {a b : B} {c d : D} (f : a ⟶ b) {g g' : c ⟶ d} (η : g ⟶ g') :
    (F.coordinateInterchanger f g).hom ≫
        F.map ((Bicategory.Prod.sectL B c).map f) ◁ F.map₂ ((Bicategory.Prod.sectR b D).map₂ η) =
      F.map₂ ((Bicategory.Prod.sectR a D).map₂ η) ▷ F.map ((Bicategory.Prod.sectL B d).map f) ≫
        (F.coordinateInterchanger f g').hom := by
  unfold coordinateInterchanger
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  apply (cancel_epi (F.mapComp ((Bicategory.Prod.sectR a D).map g) ((Bicategory.Prod.sectL B d).map f)).hom).1
  apply (cancel_mono (F.mapComp ((Bicategory.Prod.sectL B c).map f) ((Bicategory.Prod.sectR b D).map g')).inv).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id, Category.id_comp]
  rw [← F.map₂_whisker_left, ← F.map₂_whisker_right,
    ← F.map₂_comp, ← F.map₂_comp]
  congr 1
  apply Prod.ext <;>
    simp [Category.assoc, leftUnitor_inv_naturality, rightUnitor_naturality_assoc]

/-- Postcomposition preserves the entire coordinate interchanger after the two
outer compositor comparisons of the second pseudofunctor. -/
theorem comp_coordinateInterchanger {E : Type u₄} [Bicategory.{w₄, v₄} E]
    (F : Pseudofunctor (B × D) C) (H : Pseudofunctor C E)
    {a b : B} {c d : D} (f : a ⟶ b) (g : c ⟶ d) :
    (F.comp H).coordinateInterchanger f g =
      (H.mapComp (F.map ((Bicategory.Prod.sectR a D).map g)) (F.map ((Bicategory.Prod.sectL B d).map f))).symm ≪≫
        H.map₂Iso (F.coordinateInterchanger f g) ≪≫
          H.mapComp (F.map ((Bicategory.Prod.sectL B c).map f)) (F.map ((Bicategory.Prod.sectR b D).map g)) := by
  apply Iso.ext
  simp [coordinateInterchanger, Pseudofunctor.comp, Category.assoc]

end CategoryTheory.Pseudofunctor
