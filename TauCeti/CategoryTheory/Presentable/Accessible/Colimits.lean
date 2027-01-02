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

Let `κ` be a regular cardinal and let `E` be a category with colimits of shape `K`. Then the colimit
of a `K`-indexed diagram of `κ`-accessible functors `D ⥤ E`, and more generally the point of any
colimit cocone of such a diagram, is `κ`-accessible.
-/

public section

universe w

namespace CategoryTheory

open Limits

section AccessibleColimits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
  {K : Type u₃} [Category.{v₃} K] (F : K ⥤ D ⥤ E)

/-- If `E` has colimits of shape `K`, the point of any colimit cocone of a `K`-indexed diagram of
`κ`-accessible functors `D ⥤ E` is `κ`-accessible. -/
lemma Functor.isCardinalAccessible_of_isColimit {c : Cocone F} (hc : IsColimit c)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasColimitsOfShape K E]
    [∀ k, (F.obj k).IsCardinalAccessible κ] : c.pt.IsCardinalAccessible κ :=
  ⟨fun J _ _ ↦ (ObjectProperty.preservesColimitsOfShape J).prop_of_isColimit hc
    fun k ↦ (F.obj k).preservesColimitsOfShape_of_isCardinalAccessible κ J⟩

/-- If `E` has colimits of shape `K`, the colimit of a `K`-indexed diagram of `κ`-accessible
functors `D ⥤ E` is `κ`-accessible. -/
lemma Functor.isCardinalAccessible_colimit (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfShape K E] [∀ k, (F.obj k).IsCardinalAccessible κ] :
    (colimit F).IsCardinalAccessible κ :=
  Functor.isCardinalAccessible_of_isColimit F (colimit.isColimit F) κ

end AccessibleColimits

end CategoryTheory
