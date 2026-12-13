/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Finite presentability in preadditive categories

The forgetful functor from abelian groups to types preserves and reflects small filtered
colimits. Thus one can test finite presentability using the Hom groups.
-/

public section

universe w v u

namespace CategoryTheory

open Limits Opposite

/-- An object of a preadditive category is finitely presentable exactly when its
abelian-group-valued Hom functor preserves filtered colimits indexed in a universe
no larger than the Hom universe. -/
theorem isFinitelyPresentable_iff_preservesFilteredColimitsOfSize_preadditiveCoyoneda
    {C : Type u} [Category.{v} C] [Preadditive C] [UnivLE.{w, v}] {X : C} :
    IsFinitelyPresentable.{w} X ↔
      PreservesFilteredColimitsOfSize.{w, w} (preadditiveCoyoneda.obj (op X)) := by
  let H := preadditiveCoyoneda.obj (op X)
  -- Forgetting the additive structure of Hom gives the ordinary coyoneda functor.
  have hH : H ⋙ forget AddCommGrpCat = coyoneda.obj (op X) :=
    congrArg (fun F ↦ F.obj (op X)) whiskering_preadditiveCoyoneda
  have : PreservesFilteredColimitsOfSize.{w, w} (forget AddCommGrpCat.{v}) :=
    preservesFilteredColimitsOfSize_of_univLE.{v, v} _
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize, ← hH]
  refine ⟨fun _ ↦ ⟨fun J _ _ ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have : ReflectsColimitsOfShape J (forget AddCommGrpCat.{v}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves H (forget AddCommGrpCat)

end CategoryTheory
