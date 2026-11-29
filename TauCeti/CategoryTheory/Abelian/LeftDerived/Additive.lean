/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Additivity of left derived functors

Choosing projective resolutions preserves addition up to homotopy. As a consequence, the
left derived functors of an additive functor are additive. The proof is dual to
`CategoryTheory.additive_injectiveResolutions` and `CategoryTheory.Functor.additive_rightDerived`.
-/

public section

namespace CategoryTheory

variable (A : Type*) [Category* A] [Abelian A] [HasProjectiveResolutions A]

/-- Choosing projective resolutions preserves addition in the homotopy category. -/
instance additive_projectiveResolutions : (projectiveResolutions A).Additive where
  map_add {X Y} f g := by
    let P := projectiveResolution X
    let Q := projectiveResolution Y
    have h := ProjectiveResolution.liftHomotopy (f + g)
      (ProjectiveResolution.lift (f + g) P Q)
      (ProjectiveResolution.lift f P Q + ProjectiveResolution.lift g P Q)
      (ProjectiveResolution.lift_commutes _ _ _)
      (by rw [Preadditive.add_comp, ProjectiveResolution.lift_commutes,
        ProjectiveResolution.lift_commutes, Functor.map_add, Preadditive.comp_add])
    exact (HomotopyCategory.eq_of_homotopy _ _ h).trans
      (Functor.map_add (HomotopyCategory.quotient A (ComplexShape.down ℕ)))

/-- The left derived functors of an additive functor are additive. -/
instance Functor.additive_leftDerived {A : Type*} [Category* A] [Abelian A]
    [HasProjectiveResolutions A] {B : Type*} [Category* B] [Abelian B]
    (F : A ⥤ B) [F.Additive] (n : ℕ) : (F.leftDerived n).Additive :=
  inferInstanceAs (((projectiveResolutions A ⋙ F.mapHomotopyCategory _) ⋙
    HomotopyCategory.homologyFunctor B _ n).Additive)

end CategoryTheory
