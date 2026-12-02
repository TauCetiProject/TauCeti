/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.LeftDerived

import TauCeti.CategoryTheory.Abelian.LeftDerived

/-!
# Additivity of left derived functors

Choosing projective resolutions preserves addition up to homotopy. As a consequence, the
left derived functors of an additive functor are additive. The proof is dual to
`CategoryTheory.additive_injectiveResolutions` and `CategoryTheory.Functor.additive_rightDerived`.
-/

public section

open CategoryTheory

variable (A : Type*) [Category* A] [Abelian A] [HasProjectiveResolutions A]

/-- Choosing projective resolutions preserves addition in the homotopy category. -/
instance TauCeti.additive_projectiveResolutions : (projectiveResolutions A).Additive where
  map_add {X Y} f g := by
    let P := projectiveResolution X
    let Q := projectiveResolution Y
    have h := ProjectiveResolution.liftHomotopy (f + g)
      (ProjectiveResolution.lift (f + g) P Q)
      (ProjectiveResolution.lift f P Q + ProjectiveResolution.lift g P Q)
      (by simp) (by simp [Preadditive.comp_add, Preadditive.add_comp])
    exact (HomotopyCategory.eq_of_homotopy _ _ h).trans
      (Functor.map_add (HomotopyCategory.quotient A (ComplexShape.down ℕ)))

namespace CategoryTheory

/-- The left derived functors of an additive functor are additive. -/
instance Functor.additive_leftDerived {A : Type*} [Category* A] [Abelian A]
    [HasProjectiveResolutions A] {B : Type*} [Category* B] [Abelian B]
    (F : A ⥤ B) [F.Additive] (n : ℕ) : (F.leftDerived n).Additive :=
  inferInstanceAs (((projectiveResolutions A ⋙ F.mapHomotopyCategory _) ⋙
    HomotopyCategory.homologyFunctor B _ n).Additive)

namespace Functor

noncomputable section

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian B] [Abelian D]

/-- Derive a bifunctor `T : A ⥤ B ⥤ D` in its second argument, returning a bifunctor
`A ⥤ B ⥤ D`. -/
@[expose]
def leftDerivedLeft [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive]
    (n : ℕ) : A ⥤ B ⥤ D where
  obj X := (T.obj X).leftDerived n
  map f := NatTrans.leftDerived (T.map f) n

/-- On a fixed first argument, `T.leftDerivedLeft n` is `(T.obj X).leftDerived n`. -/
@[simp]
theorem leftDerivedLeft_obj [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive]
    (n : ℕ) (X : A) : (T.leftDerivedLeft n).obj X = (T.obj X).leftDerived n :=
  rfl

/-- On a morphism in the first argument, `T.leftDerivedLeft n` acts by `NatTrans.leftDerived`. -/
@[simp]
theorem leftDerivedLeft_map [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive]
    (n : ℕ) {X X' : A} (f : X ⟶ X') :
    (T.leftDerivedLeft n).map f = NatTrans.leftDerived (T.map f) n :=
  rfl

/-- For a fixed first argument, `T.leftDerivedLeft n` is additive in the second argument. -/
instance [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] (n : ℕ) (X : A) :
    ((T.leftDerivedLeft n).obj X).Additive :=
  inferInstanceAs ((T.obj X).leftDerived n).Additive

/-- `T.leftDerivedLeft n` is additive in the first argument when `T` is. -/
instance [Preadditive A] [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [T.Additive]
    [∀ X, (T.obj X).Additive] (n : ℕ) : (T.leftDerivedLeft n).Additive where
  map_add {X Y} f g := by
    rw [leftDerivedLeft_map, Functor.map_add, NatTrans.leftDerived_add]
    rfl

end

end Functor

end CategoryTheory
