/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additivity of functors into and out of functor categories

Additivity of a functor into a functor category can be checked by evaluating at each object.
Flipping a bifunctor twice keeps the additivity of its slices. The functor sending an object to the
constant functor on it is additive, and so is the functor sending a diagram to its limit.

Restriction along a functor is additive (Mathlib's instance for `Functor.whiskeringLeft`), which is
stated here for `Functor.whiskerLeft` itself.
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

/-- The functor sending a diagram in a preadditive category to its limit is additive. -/
instance additive_lim {J D : Type*} [Category* J] [Category* D] [Preadditive D]
    [Limits.HasLimitsOfShape J D] : (Limits.lim : (J ⥤ D) ⥤ D).Additive where
  map_add := Limits.limit.hom_ext fun j ↦ by simp

section WhiskerLeft

variable {B C D : Type*} [Category* B] [Category* C] [Category* D] (H : B ⥤ C) {F G : C ⥤ D}

/-- The restriction of a zero natural transformation along a functor is zero. -/
@[simp]
theorem whiskerLeft_zero [Limits.HasZeroMorphisms D] : whiskerLeft H (0 : F ⟶ G) = 0 := by
  ext
  simp

variable [Preadditive D]

/-- Restriction along a functor preserves sums of natural transformations. -/
@[simp]
theorem whiskerLeft_add (α β : F ⟶ G) :
    whiskerLeft H (α + β) = whiskerLeft H α + whiskerLeft H β := by
  simp only [← whiskeringLeft_obj_map, map_add]

/-- Restriction along a functor preserves differences of natural transformations. -/
@[simp]
theorem whiskerLeft_sub (α β : F ⟶ G) :
    whiskerLeft H (α - β) = whiskerLeft H α - whiskerLeft H β := by
  simp only [← whiskeringLeft_obj_map, map_sub]

end WhiskerLeft

end CategoryTheory.Functor
