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
@[simps! obj map map₂]
def associator : StrictPseudofunctor ((B × C) × D) (B × (C × D)) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (Equiv.prodAssoc B C D)
        (fun a b => CategoryTheory.prod.associator
          (a.1.1 ⟶ b.1.1) (a.1.2 ⟶ b.1.2) (a.2 ⟶ b.2)) }

/-- Reassociate a triple product of bicategories to the left, preserving
identity, composition and coherence by a strict 2-functor. -/
@[simps! obj map map₂]
def inverseAssociator : StrictPseudofunctor (B × (C × D)) ((B × C) × D) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (Equiv.prodAssoc B C D).symm
        (fun a b => CategoryTheory.prod.inverseAssociator
          (a.1 ⟶ b.1) (a.2.1 ⟶ b.2.1) (a.2.2 ⟶ b.2.2))
      map₂_left_unitor := by
        intro a b f
        dsimp [PrelaxFunctor.mkOfHomFunctors, CategoryTheory.prod.inverseAssociator]
        simp
      map₂_right_unitor := by
        intro a b f
        dsimp [PrelaxFunctor.mkOfHomFunctors, CategoryTheory.prod.inverseAssociator]
        simp
      map₂_associator := by
        intro a b c d f g h
        dsimp [PrelaxFunctor.mkOfHomFunctors, CategoryTheory.prod.inverseAssociator]
        simp }

end CategoryTheory.Bicategory.Prod
