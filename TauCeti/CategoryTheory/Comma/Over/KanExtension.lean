/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Right Kan extensions along `Over.forget`

In a category `C` with binary products, the forgetful functor `Over.forget X` has the right
adjoint `Over.star X`, sending `Y` to the projection `X ⨯ Y ⟶ X`. This file records that, as a
consequence, every presheaf on `Over X` has a pointwise right Kan extension along
`(Over.forget X).op`, with value at `Y` the value at `X ⨯ Y`; so restriction of presheaves along
`Over.forget X` has a right adjoint. This is the input that
`CategoryTheory.GrothendieckTopology.isLeftAdjoint_overPullback` asks for. In a preordered set
with binary infima, such as the open subsets of a topological space, the product is the infimum
and the value at `V` is the value at `V ⊓ U`.

## Main results

* `TauCeti.CategoryTheory.hasPointwiseRightKanExtension_overForget_op`: every presheaf on
  `Over X` has a pointwise right Kan extension along `(Over.forget X).op`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.CategoryTheory

universe u v w w'

/-- In a category with binary products, restriction of presheaves to `Over X` has a right adjoint:
the right Kan extension along `Over.forget X` exists, and its value at `Y` is the value at
`X ⨯ Y`. The object `Over.star X` of `X ⨯ Y` is the initial structured arrow at `Y`, provided by
the adjunction `Over.forget X ⊣ Over.star X`. -/
instance hasPointwiseRightKanExtension_overForget_op {C : Type u} [Category.{w'} C]
    [HasBinaryProducts C] (X : C) {D : Type v} [Category.{w} D] (F : (Over X)ᵒᵖ ⥤ D) :
    (Over.forget X).op.HasPointwiseRightKanExtension F := fun Y ↦
  haveI : HasInitial (StructuredArrow Y (Over.forget X).op) :=
    (mkInitialOfLeftAdjoint _ (Over.forgetAdjStar X).op Y).hasInitial
  inferInstance

end TauCeti.CategoryTheory
