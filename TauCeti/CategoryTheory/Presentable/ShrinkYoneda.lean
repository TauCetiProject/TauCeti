/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.CategoryTheory.ShrinkYoneda

import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Accessibility of shrunken covariant representables

The shrunken covariant representable of a `κ`-presentable object is `κ`-accessible.
-/

public section

universe w v u

namespace CategoryTheory

open Limits Opposite

variable {C : Type u} [Category.{v} C]

/-- Shrinking a covariant representable to universe `w` preserves its accessibility class. -/
lemma isCardinalAccessible_shrinkCoyoneda_obj (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [LocallySmall.{w} C] (X : C) [IsCardinalPresentable X κ] :
    (shrinkCoyoneda.{w}.obj (op X)).IsCardinalAccessible κ := by
  have h₁ : (coyoneda.obj (op X) ⋙ uliftFunctor.{w, v}).IsCardinalAccessible κ :=
    inferInstance
  have h₂ := Functor.isCardinalAccessible_of_natIso
    (shrinkCoyonedaObjCompUliftFunctorIso.{w, v} (op X)).symm κ
  refine ⟨fun J _ _ ↦ ?_⟩
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (shrinkCoyoneda.{w}.obj (op X) ⋙ uliftFunctor.{v, w}) κ J
  exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{v, w}

end CategoryTheory
