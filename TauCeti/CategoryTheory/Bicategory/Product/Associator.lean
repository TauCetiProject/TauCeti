/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Products.Associator

/-!
# Reassociation of cartesian products of bicategories

Rebracketing a triple cartesian product gives strict 2-functors in both
directions, even when the three bicategories are weak. On each hom-category
we reuse the ordinary category product associator and its inverse.

These functors supply the change of domain between the two iterations of a
binary tensor pseudofunctor. Strictness here concerns preservation by the
rebracketing functors; the associators of the three factors remain present.
-/

public section

namespace CategoryTheory.Bicategory.Prod

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable (B : Type u₁) [Bicategory.{w₁, v₁} B]
  (C : Type u₂) [Bicategory.{w₂, v₂} C]
  (D : Type u₃) [Bicategory.{w₃, v₃} D]

/-- Reassociate a triple product of bicategories to the right, preserving
identity, composition and coherence by a strict 2-functor. -/
def associator : StrictPseudofunctor ((B × C) × D) (B × (C × D)) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (Equiv.prodAssoc B C D)
        (fun a b => CategoryTheory.prod.associator
          (a.1.1 ⟶ b.1.1) (a.1.2 ⟶ b.1.2) (a.2 ⟶ b.2))
      map₂_whisker_left := by
        intro a b c f g g' η
        dsimp [PrelaxFunctor.mkOfHomFunctors, PrelaxFunctorStruct.mkOfHomPrefunctors,
          Functor.toPrefunctor, CategoryTheory.prod.associator, Bicategory.prod]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      map₂_whisker_right := by
        intro a b c f f' η g
        dsimp [PrelaxFunctor.mkOfHomFunctors, PrelaxFunctorStruct.mkOfHomPrefunctors,
          Functor.toPrefunctor, CategoryTheory.prod.associator, Bicategory.prod]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      map₂_left_unitor := by
        intro a b f
        dsimp [PrelaxFunctor.mkOfHomFunctors, PrelaxFunctorStruct.mkOfHomPrefunctors,
          Functor.toPrefunctor, CategoryTheory.prod.associator, Bicategory.prod]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      map₂_right_unitor := by
        intro a b f
        dsimp [PrelaxFunctor.mkOfHomFunctors, PrelaxFunctorStruct.mkOfHomPrefunctors,
          Functor.toPrefunctor, CategoryTheory.prod.associator, Bicategory.prod]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      map₂_associator := by
        intro a b c d f g h
        dsimp [PrelaxFunctor.mkOfHomFunctors, PrelaxFunctorStruct.mkOfHomPrefunctors,
          Functor.toPrefunctor, CategoryTheory.prod.associator, Bicategory.prod]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] }

/-- Reassociate a triple product of bicategories to the left, preserving
identity, composition and coherence by a strict 2-functor. -/
def inverseAssociator : StrictPseudofunctor (B × (C × D)) ((B × C) × D) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (Equiv.prodAssoc B C D).symm
        (fun a b => CategoryTheory.prod.inverseAssociator
          (a.1 ⟶ b.1) (a.2.1 ⟶ b.2.1) (a.2.2 ⟶ b.2.2))
      map₂_whisker_left := by
        intro a b c f g g' η
        dsimp [PrelaxFunctor.mkOfHomFunctors, PrelaxFunctorStruct.mkOfHomPrefunctors,
          Functor.toPrefunctor, CategoryTheory.prod.inverseAssociator, Bicategory.prod]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      map₂_whisker_right := by
        intro a b c f f' η g
        dsimp [PrelaxFunctor.mkOfHomFunctors, PrelaxFunctorStruct.mkOfHomPrefunctors,
          Functor.toPrefunctor, CategoryTheory.prod.inverseAssociator, Bicategory.prod]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      map₂_left_unitor := by
        intro a b f
        dsimp [PrelaxFunctor.mkOfHomFunctors, PrelaxFunctorStruct.mkOfHomPrefunctors,
          Functor.toPrefunctor, CategoryTheory.prod.inverseAssociator, Bicategory.prod]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      map₂_right_unitor := by
        intro a b f
        dsimp [PrelaxFunctor.mkOfHomFunctors, PrelaxFunctorStruct.mkOfHomPrefunctors,
          Functor.toPrefunctor, CategoryTheory.prod.inverseAssociator, Bicategory.prod]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      map₂_associator := by
        intro a b c d f g h
        dsimp [PrelaxFunctor.mkOfHomFunctors, PrelaxFunctorStruct.mkOfHomPrefunctors,
          Functor.toPrefunctor, CategoryTheory.prod.inverseAssociator, Bicategory.prod]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] }

/-- Right rebracketing acts on objects by the usual cartesian product associator. -/
@[simp]
theorem associator_obj (a : (B × C) × D) :
    (associator B C D).obj a = (a.1.1, (a.1.2, a.2)) := by
  unfold associator
  rfl

/-- Right rebracketing reassociates the three component 1-morphisms. -/
@[simp]
theorem associator_map {a b : (B × C) × D} (f : a ⟶ b) :
    HEq ((associator B C D).map f) (f.1.1, (f.1.2, f.2)) := by
  unfold associator
  rfl

/-- Right rebracketing reassociates the three component 2-morphisms. -/
@[simp]
theorem associator_map₂ {a b : (B × C) × D} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq ((associator B C D).map₂ η) (η.1.1, (η.1.2, η.2)) := by
  unfold associator
  rfl

/-- Left rebracketing acts on objects by the inverse cartesian product associator. -/
@[simp]
theorem inverseAssociator_obj (a : B × (C × D)) :
    (inverseAssociator B C D).obj a = ((a.1, a.2.1), a.2.2) := by
  unfold inverseAssociator
  rfl

/-- Left rebracketing reassociates the three component 1-morphisms. -/
@[simp]
theorem inverseAssociator_map {a b : B × (C × D)} (f : a ⟶ b) :
    HEq ((inverseAssociator B C D).map f) ((f.1, f.2.1), f.2.2) := by
  unfold inverseAssociator
  rfl

/-- Left rebracketing reassociates the three component 2-morphisms. -/
@[simp]
theorem inverseAssociator_map₂ {a b : B × (C × D)} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq ((inverseAssociator B C D).map₂ η) ((η.1, η.2.1), η.2.2) := by
  unfold inverseAssociator
  rfl

end CategoryTheory.Bicategory.Prod
