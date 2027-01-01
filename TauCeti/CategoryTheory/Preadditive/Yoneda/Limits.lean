/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# The preadditive coYoneda functors preserve limits of any size

For an object `X` of a preadditive category `C` with morphisms in `Type v`, Mathlib shows that the
functor `Hom(X, -)` to abelian groups preserves limits indexed by categories in `Type v`
(`CategoryTheory.preservesLimits_preadditiveCoyoneda_obj`). It preserves the limits of every size
(`TauCeti.CategoryTheory.preservesLimitsOfSize_preadditiveCoyoneda_obj`), as the underlying functor
to types does. Hence so does its composite with `AddCommGrpCat.uliftFunctor`, whose target has
products indexed by types in a larger universe; that composite is computed on elements by
`TauCeti.CategoryTheory.preadditiveCoyoneda_obj_comp_uliftFunctor_map_up`.
-/

public section

universe w' w v u

open CategoryTheory Limits

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The functor `Hom(X, -)` from a preadditive category to abelian groups preserves limits of every
size. -/
instance preservesLimitsOfSize_preadditiveCoyoneda_obj (X : Cᵒᵖ) :
    PreservesLimitsOfSize.{w', w} (preadditiveCoyoneda.obj X) where
  preservesLimitsOfShape := ⟨⟨fun hc ↦
    -- the underlying functor to types is `coyoneda.obj X`, by definition
    ⟨isLimitOfReflects (forget AddCommGrpCat) (isLimitOfPreserves (coyoneda.obj X) hc)⟩⟩⟩

/-- The functor `Hom(X, -)` to abelian groups, lifted to a larger universe, sends a morphism `f` to
composition with `f`, on the lift of a morphism `x : X ⟶ Y`. -/
theorem preadditiveCoyoneda_obj_comp_uliftFunctor_map_up (X : Cᵒᵖ) {Y Z : C} (f : Y ⟶ Z)
    (x : X.unop ⟶ Y) :
    (preadditiveCoyoneda.obj X ⋙ AddCommGrpCat.uliftFunctor.{w}).map f (ULift.up x) =
      ULift.up (x ≫ f) :=
  (rfl)

end TauCeti.CategoryTheory
