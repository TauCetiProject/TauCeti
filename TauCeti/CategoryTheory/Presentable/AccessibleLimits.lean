/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import TauCeti.CategoryTheory.Presentable.AdjointFunctorTheorems
public import TauCeti.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Accessible categories with limits are cocomplete

The restricted Yoneda embedding determined by a small dense category of presentable objects is
accessible and continuous. The accessible right-adjoint functor theorem therefore makes it
reflective in a presheaf category. This proves that an accessible category is complete exactly when
it is cocomplete, without restricting the accessibility cardinal.

## Main results

* `CategoryTheory.Functor.isCardinalAccessible_restrictedShrinkYoneda`: restricted Yoneda along
  `κ`-presentable objects is `κ`-accessible.
* `CategoryTheory.Presheaf.reflectiveRestrictedShrinkYonedaOfHasLimits`: the
  restricted-Yoneda reflector from the accessible right-adjoint functor theorem.
* `CategoryTheory.hasLimitsOfSize_iff_hasColimitsOfSize`: accessible categories are complete
  exactly when they are cocomplete.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, Corollary 2.47.
-/

public section

universe w v v' u u'

namespace CategoryTheory

open Limits Opposite

variable {C : Type u} [Category.{v} C]

namespace Functor

/-- Restricted Yoneda along `κ`-presentable objects is `κ`-accessible. -/
lemma isCardinalAccessible_restrictedShrinkYoneda
    {A : Type u'} [Category.{v'} A] [LocallySmall.{w} C]
    (F : A ⥤ C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ a, IsCardinalPresentable (F.obj a) κ] :
    (Presheaf.restrictedShrinkYoneda.{w} F).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    apply preservesColimitsOfShape_of_evaluation
    rintro ⟨a⟩
    have := preservesColimitsOfShape_of_isCardinalPresentable (F.obj a) κ J
    have : PreservesColimitsOfShape J
        ((Presheaf.restrictedShrinkYoneda.{w} F ⋙
          (evaluation _ _).obj (op a)) ⋙ uliftFunctor.{v, w}) :=
      preservesColimitsOfShape_of_natIso
        (shrinkCoyonedaObjCompUliftFunctorIso.{w} (op (F.obj a))).symm
    exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{v, w}

end Functor

namespace Presheaf

/-- The accessible right-adjoint functor theorem gives a reflector for restricted Yoneda along a
small dense category in a complete accessible category. -/
@[instance_reducible]
noncomputable def reflectiveRestrictedShrinkYonedaOfHasLimits
    {A : Type w} [SmallCategory A] (F : A ⥤ C)
    [IsAccessibleCategory.{w} C] [HasLimitsOfSize.{w, w} C] [F.IsDense] :
    Reflective (restrictedShrinkYoneda.{w} F) := by
  let R := restrictedShrinkYoneda.{w} F
  let h := ((⊤ : ObjectProperty A).map F).le_isCardinalPresentable.{w}
  let κ := Classical.choose h
  let _ : Fact κ.IsRegular := Classical.choose (Classical.choose_spec h)
  let _ (a : A) : IsCardinalPresentable (F.obj a) κ :=
    (Classical.choose_spec (Classical.choose_spec h)) _
      (ObjectProperty.prop_map_obj _ _ (by simp))
  haveI : R.IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_restrictedShrinkYoneda F κ
  haveI : R.IsAccessible.{w} := R.isAccessible_of_isCardinalAccessible κ
  haveI : PreservesLimitsOfSize.{w, w} R := by
    dsimp [R, restrictedShrinkYoneda]
    infer_instance
  haveI : R.IsRightAdjoint :=
    (Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits R).2
      ⟨inferInstance, inferInstance⟩
  exact { L := R.leftAdjoint, adj := Adjunction.ofIsRightAdjoint R }

end Presheaf

namespace IsAccessibleCategory

/-- A complete accessible category has all colimits of its accessibility universe. -/
theorem hasColimitsOfSize (C : Type u) [Category.{v} C] [IsAccessibleCategory.{w} C]
    [HasLimitsOfSize.{w, w} C] : HasColimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  let F := (equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
    (isCardinalPresentable C κ).ι
  let R := Presheaf.restrictedShrinkYoneda.{w} F
  let : Reflective R := Presheaf.reflectiveRestrictedShrinkYonedaOfHasLimits F
  exact hasColimits_of_reflective R

/-- A cocomplete accessible category has all limits of its accessibility universe. -/
theorem hasLimitsOfSize (C : Type u) [Category.{v} C] [IsAccessibleCategory.{w} C]
    [HasColimitsOfSize.{w, w} C] : HasLimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  exact IsCardinalAccessibleCategory.hasLimitsOfSize κ

end IsAccessibleCategory

/-- An accessible category is complete exactly when it is cocomplete. -/
theorem hasLimitsOfSize_iff_hasColimitsOfSize [IsAccessibleCategory.{w} C] :
    HasLimitsOfSize.{w, w} C ↔ HasColimitsOfSize.{w, w} C :=
  ⟨fun _ ↦ IsAccessibleCategory.hasColimitsOfSize C,
    fun _ ↦ IsAccessibleCategory.hasLimitsOfSize C⟩

end CategoryTheory
