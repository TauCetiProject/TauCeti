/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.RestrictedYoneda
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Accessibility of the restricted Yoneda functor

For a functor `F : A ⥤ C`, the restricted Yoneda functor `Presheaf.restrictedShrinkYoneda F` sends
an object `X` of `C` to the presheaf `a ↦ (F.obj a ⟶ X)` on `A`. It preserves the colimits that are
preserved by all the functors `Hom(F.obj a, -)`.

## Main results

* `CategoryTheory.Functor.isCardinalAccessible_restrictedShrinkYoneda`: if every `F.obj a` is
  `κ`-presentable, then `Presheaf.restrictedShrinkYoneda F` is `κ`-accessible.
* `CategoryTheory.Functor.preservesFilteredColimits_restrictedShrinkYoneda`: if every `F.obj a` is
  finitely presentable, then `Presheaf.restrictedShrinkYoneda F` preserves filtered colimits.
-/

public section

universe w v u

namespace CategoryTheory.Functor

open Limits Opposite Cardinal

attribute [local instance] fact_isRegular_aleph0

/-- Restricted Yoneda along `κ`-presentable objects is `κ`-accessible. -/
lemma isCardinalAccessible_restrictedShrinkYoneda {A : Type*} [Category* A]
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    (F : A ⥤ C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ a, IsCardinalPresentable (F.obj a) κ] :
    (Presheaf.restrictedShrinkYoneda.{w} F).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    apply preservesColimitsOfShape_of_evaluation
    rintro ⟨a⟩
    have := preservesColimitsOfShape_of_isCardinalPresentable (F.obj a) κ J
    -- By definition of `restrictedShrinkYoneda`, evaluating it at `a` gives `Hom(F.obj a, -)`.
    let e : Presheaf.restrictedShrinkYoneda.{w} F ⋙ (evaluation _ _).obj (op a) ≅
        shrinkCoyoneda.{w}.obj (op (F.obj a)) := Iso.refl _
    have : PreservesColimitsOfShape J
        ((Presheaf.restrictedShrinkYoneda.{w} F ⋙
          (evaluation _ _).obj (op a)) ⋙ uliftFunctor.{v, w}) :=
      preservesColimitsOfShape_of_natIso
        (isoWhiskerRight e _ ≪≫ shrinkCoyonedaObjCompUliftFunctorIso.{w} (op (F.obj a))).symm
    exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{v, w}

/-- The restricted shrunk Yoneda functor along a functor landing in finitely presentable objects
preserves filtered colimits. -/
instance preservesFilteredColimits_restrictedShrinkYoneda {C : Type*} [Category* C]
    {D : Type u} [Category.{v} D] [LocallySmall.{w} D] (F : C ⥤ D)
    [∀ c, IsFinitelyPresentable.{w} (F.obj c)] :
    PreservesFilteredColimitsOfSize.{w, w} (Presheaf.restrictedShrinkYoneda.{w} F) :=
  IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mp
    (isCardinalAccessible_restrictedShrinkYoneda F ℵ₀)

end CategoryTheory.Functor
