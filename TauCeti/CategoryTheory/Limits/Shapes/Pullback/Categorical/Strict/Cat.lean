/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict

/-!
# Pullbacks in `Cat` and strict categorical pullbacks

The universal properties give mutually inverse functors, with equality of the composites
to the identities. In particular this comparison preserves strict lifting properties.
-/

public section

open CategoryTheory

namespace TauCeti.StrictCategoricalPullback

universe v u

variable {A B S T : Cat.{v, u}} {top : A ⟶ B} {left : A ⟶ S} {right : B ⟶ T}
  {bottom : S ⟶ T}

/-- The vertex of a pullback in `Cat` is isomorphic to the strict categorical pullback. -/
noncomputable def isoOfIsPullback (sq : IsPullback top left right bottom) :
    IsoCat A (StrictCategoricalPullback right.toFunctor bottom.toFunctor) := by
  let F := right.toFunctor
  let G := bottom.toFunctor
  let comparison := lift top.toFunctor left.toFunctor (show top.toFunctor ⋙ F =
    left.toFunctor ⋙ G from congrArg Cat.Hom.toFunctor sq.w)
  let back := sq.lift (π₁ F G).toCatHom (π₂ F G).toCatHom
    (Cat.ext π₁_comp_eq_π₂_comp)
  have fst : back ≫ top = (π₁ F G).toCatHom := sq.lift_fst _ _ _
  have snd : back ≫ left = (π₂ F G).toCatHom := sq.lift_snd _ _ _
  exact
    { functor := comparison
      inverse := back.toFunctor
      unit_eq := by
        -- Taking underlying functors sends the identity and composition in Cat to 𝟭 and ⋙.
        suffices 𝟙 A = comparison.toCatHom ≫ back from congrArg Cat.Hom.toFunctor this
        apply sq.hom_ext
        · rw [Category.id_comp, Category.assoc, fst]
          exact Cat.ext (lift_comp_π₁ top.toFunctor left.toFunctor
            (congrArg Cat.Hom.toFunctor sq.w)).symm
        · rw [Category.id_comp, Category.assoc, snd]
          exact Cat.ext (lift_comp_π₂ top.toFunctor left.toFunctor
            (congrArg Cat.Hom.toFunctor sq.w)).symm
      counit_eq := functor_ext (congrArg Cat.Hom.toFunctor fst) (congrArg Cat.Hom.toFunctor snd) }

/-- The comparison followed by the second projection is the left side of the square. -/
@[simp]
theorem isoOfIsPullback_comp_π₂ (sq : IsPullback top left right bottom) :
    (isoOfIsPullback sq).functor ⋙ π₂ right.toFunctor bottom.toFunctor = left.toFunctor :=
  lift_comp_π₂ top.toFunctor left.toFunctor (congrArg Cat.Hom.toFunctor sq.w)

end TauCeti.StrictCategoricalPullback
