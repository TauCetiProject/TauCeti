/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits

/-!
# Colimits of accessible functors

For a regular cardinal `κ`, a pointwise colimit of `κ`-accessible functors is `κ`-accessible
when the colimit over the indexing category exists. The same conclusion holds for the point of
any colimit cocone of such functors.
-/

public section

universe w

namespace CategoryTheory

open Limits

section AccessibleColimits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
  {K : Type u₃} [Category.{v₃} K] (F : K ⥤ D ⥤ E)

/-- Any colimit cocone of `κ`-accessible functors has a `κ`-accessible point. -/
lemma Functor.isCardinalAccessible_of_isColimit {c : Cocone F} (hc : IsColimit c)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasColimitsOfShape K E]
    [∀ k, (F.obj k).IsCardinalAccessible κ] : c.pt.IsCardinalAccessible κ :=
  ⟨fun J _ _ ↦ (ObjectProperty.preservesColimitsOfShape J).prop_of_isColimit hc
    fun k ↦ (F.obj k).preservesColimitsOfShape_of_isCardinalAccessible κ J⟩

/-- A pointwise colimit of `κ`-accessible functors is `κ`-accessible. -/
lemma Functor.isCardinalAccessible_colimit (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfShape K E] [∀ k, (F.obj k).IsCardinalAccessible κ] :
    (colimit F).IsCardinalAccessible κ :=
  Functor.isCardinalAccessible_of_isColimit F (colimit.isColimit F) κ

end AccessibleColimits

end CategoryTheory
