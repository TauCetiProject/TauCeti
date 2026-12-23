/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additivity of functors into functor categories

Additivity of a functor into a functor category can be checked by evaluating at each object.
Flipping a bifunctor twice keeps the additivity of its slices. The functor sending an object to the
constant functor on it is additive. The biproduct of two additive functors is additive.
-/

public section

namespace CategoryTheory.Functor

/-- A functor into a functor category is additive if its evaluations at all objects are additive. -/
theorem additive_of_flip_obj {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Preadditive A] [Preadditive D] (T : A ⥤ B ⥤ D)
    [∀ Y, (T.flip.obj Y).Additive] : T.Additive where
  map_add := NatTrans.ext (funext fun Y ↦ (T.flip.obj Y).map_add)

/-- The evaluations of an additive functor into a functor category are additive. -/
-- The flipped functor at `Y` is `T` followed by evaluation at `Y`, a composite of additive
-- functors; the statement keeps the `flip` form so that instance search finds it.
instance additive_flip_obj {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Preadditive A] [Preadditive D] (T : A ⥤ B ⥤ D) [T.Additive] (Y : B) :
    (T.flip.obj Y).Additive :=
  inferInstanceAs (T ⋙ (evaluation B D).obj Y).Additive

/-- The slices of a twice-flipped bifunctor are additive when the original slices are. -/
instance additive_flip_flip_obj {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Preadditive B] [Preadditive D] (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] (X : A) :
    (T.flip.flip.obj X).Additive where
  map_add := (T.obj X).map_add

/-- The functor sending an object to the constant functor on it is additive. -/
instance additive_const {J D : Type*} [Category* J] [Category* D] [Preadditive D] :
    (Functor.const J : D ⥤ J ⥤ D).Additive where

section Biproduct

open Limits

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts D] (F G : C ⥤ D) [F.Additive] [G.Additive]

/-- The pointwise biproduct `X ↦ F X ⊞ G X` of two additive functors is additive. -/
instance additive_pointwiseBinaryBicone_pt : (pointwiseBinaryBicone F G).pt.Additive where
  map_add {X Y f g} := by
    have h : biprod.map (F.map f + F.map g) (G.map f + G.map g) =
        biprod.map (F.map f) (G.map f) + biprod.map (F.map g) (G.map g) := by ext <;> simp
    -- The value of the pointwise biproduct at a morphism is this `biprod.map` by definition.
    exact (congrArg₂ biprod.map F.map_add G.map_add).trans h

/-- The biproduct of two additive functors is additive. -/
instance additive_biprod : (F ⊞ G).Additive :=
  additive_of_iso (biprod.uniqueUpToIso F G (pointwiseBinaryBicone.isBilimit F G))

end Biproduct

end CategoryTheory.Functor
