/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import TauCeti.CategoryTheory.Presentable.AdjointFunctorTheorems
public import TauCeti.CategoryTheory.Presentable.LocallyPresentable
import TauCeti.CategoryTheory.Presentable.RestrictedYoneda
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Accessible categories with limits are cocomplete

Let `C` be an accessible category with all small limits. For a regular cardinal `κ` such that `C` is
`κ`-accessible, the restricted Yoneda functor of the `κ`-presentable objects is accessible and
preserves limits, so by the adjoint functor theorem it exhibits `C` as a reflective subcategory of a
presheaf category. Hence `C` has all small colimits. Together with the converse
`CategoryTheory.IsAccessibleCategory.hasLimitsOfSize`, this shows that an accessible category is
complete exactly when it is cocomplete.

## Main results

* `CategoryTheory.IsAccessibleCategory.hasColimitsOfSize`: an accessible category with all small
  limits has all small colimits.
* `CategoryTheory.hasLimitsOfSize_iff_hasColimitsOfSize`: an accessible category is complete exactly
  when it is cocomplete.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, Corollary 2.47.
-/

public section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

namespace IsAccessibleCategory

/-- A complete accessible category has all colimits of its accessibility universe. -/
theorem hasColimitsOfSize (C : Type u) [Category.{v} C] [IsAccessibleCategory.{w} C]
    [HasLimitsOfSize.{w, w} C] : HasColimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  let F := (equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
    (isCardinalPresentable C κ).ι
  let R := Presheaf.restrictedShrinkYoneda.{w} F
  have (a : SmallModel.{w} (isCardinalPresentable C κ).FullSubcategory) :
      IsCardinalPresentable (F.obj a) κ :=
    ((equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse.obj a).property
  have : R.IsCardinalAccessible κ := Functor.isCardinalAccessible_restrictedShrinkYoneda F κ
  have : R.IsAccessible.{w} := R.isAccessible_of_isCardinalAccessible κ
  have : PreservesLimitsOfSize.{w, w} R := by
    dsimp [R, Presheaf.restrictedShrinkYoneda]
    infer_instance
  have : R.IsRightAdjoint :=
    (Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits R).2
      ⟨inferInstance, inferInstance⟩
  let : Reflective R := { L := R.leftAdjoint, adj := Adjunction.ofIsRightAdjoint R }
  exact hasColimits_of_reflective R

end IsAccessibleCategory

/-- An accessible category is complete exactly when it is cocomplete. -/
theorem hasLimitsOfSize_iff_hasColimitsOfSize [IsAccessibleCategory.{w} C] :
    HasLimitsOfSize.{w, w} C ↔ HasColimitsOfSize.{w, w} C :=
  ⟨fun _ ↦ IsAccessibleCategory.hasColimitsOfSize C,
    fun _ ↦ IsAccessibleCategory.hasLimitsOfSize C⟩

end CategoryTheory
