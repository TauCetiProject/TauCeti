/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument

/-!
# The successor stages of the small object iteration

Let `I` be a class of morphisms that permits the small object argument for a regular cardinal `κ`.
Mathlib's `SmallObject.iterationFunctor I κ` is the transfinite sequence of endofunctors of the
arrow category whose colimit is the small object construction. This file describes its successor
stages: such a stage is the previous one followed by one step `SmallObject.functor I.homFamily` of
the construction (`SmallObject.iterationFunctorObjSuccIso`), and the transition map is the inclusion
`SmallObject.ε I.homFamily` (`SmallObject.iterationFunctor_map_succ`). For the bottom stage and the
stages at limits, see `SmallObject.transfiniteCompositionOfShapeSuccStructPropιIteration`.

These are the corresponding statements of Mathlib's
`Mathlib/CategoryTheory/SmallObject/TransfiniteIteration.lean`, by Joël Riou, for the successor
structure `SmallObject.succStruct I κ`.
-/

public section

universe w v u

namespace CategoryTheory.SmallObject

variable {C : Type u} [Category.{v} C] (I : MorphismProperty C) (κ : Cardinal.{w})
  [Fact κ.IsRegular] [OrderBot κ.ord.ToType] [I.IsCardinalForSmallObjectArgument κ]

/-- A successor stage of the small object construction is the previous stage followed by one step of
the construction. -/
noncomputable def iterationFunctorObjSuccIso (j : κ.ord.ToType) :
    have := hasColimitsOfShape_discrete I κ
    have := hasPushouts I κ
    (iterationFunctor I κ).obj (Order.succ j) ≅
      (iterationFunctor I κ).obj j ⋙ functor I.homFamily :=
  have := hasIterationOfShape I κ
  have := Cardinal.noMaxOrder (Fact.elim inferInstance : κ.IsRegular).aleph0_le
  -- By definition, the successor operation of `succStruct I κ` is composition with
  -- `functor I.homFamily`.
  (succStruct I κ).iterationFunctorObjSuccIso j (not_isMax j)

/-- The map from a stage of the small object construction to the next one is the inclusion into one
step of the construction. -/
@[reassoc]
lemma iterationFunctor_map_succ (j : κ.ord.ToType) :
    have := hasColimitsOfShape_discrete I κ
    have := hasPushouts I κ
    (iterationFunctor I κ).map (homOfLE (Order.le_succ j)) =
      Functor.whiskerLeft ((iterationFunctor I κ).obj j) (ε I.homFamily) ≫
        (iterationFunctorObjSuccIso I κ j).inv :=
  have := hasIterationOfShape I κ
  have := Cardinal.noMaxOrder (Fact.elim inferInstance : κ.IsRegular).aleph0_le
  (succStruct I κ).iterationFunctor_map_succ j (not_isMax j)

end CategoryTheory.SmallObject
