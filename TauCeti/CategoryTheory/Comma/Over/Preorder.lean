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
public import Mathlib.CategoryTheory.Limits.Preorder

/-!
# The lower interval `Over U` of a preordered set

For an element `U` of a preordered set `P`, the category `Over U` is the lower interval of `U`.
This file records that the forgetful functor `Over.forget U` is full, so fully faithful, and that
when `P` has binary infima, restriction of presheaves along `Over.forget U` has a right adjoint:
the right Kan extension along `Over.forget U` exists, with value at `V` the value at `V ⊓ U`.
The latter is the input that `CategoryTheory.GrothendieckTopology.isLeftAdjoint_overPullback`
asks for.

## Main results

* `TauCeti.CategoryTheory.full_overForget`: `Over.forget U` is full.
* `TauCeti.CategoryTheory.hasPointwiseRightKanExtension_overForget_op`: every presheaf on
  `Over U` has a pointwise right Kan extension along `(Over.forget U).op`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.CategoryTheory

universe u v w

/-- In a preordered set, the forgetful functor from the lower interval `Over U` is full. -/
instance full_overForget {P : Type u} [Preorder P] (U : P) : (Over.forget U).Full where
  map_surjective f := ⟨Over.homMk f (Subsingleton.elim _ _), rfl⟩

/-- In a preordered set with binary infima, restriction of presheaves to `Over U` has a right
adjoint: the right Kan extension along `Over.forget U` exists, and its value at `V` is the value
at `V ⊓ U`. Among the objects of `Over U` below `V`, the infimum `V ⊓ U` is the largest one, the
initial object that the adjunction `Over.forget U ⊣ Over.star U` provides. -/
instance hasPointwiseRightKanExtension_overForget_op {P : Type u} [SemilatticeInf P] (U : P)
    {D : Type v} [Category.{w} D] (F : (Over U)ᵒᵖ ⥤ D) :
    (Over.forget U).op.HasPointwiseRightKanExtension F := fun V ↦
  haveI : HasInitial (StructuredArrow V (Over.forget U).op) :=
    (mkInitialOfLeftAdjoint _ (Over.forgetAdjStar U).op V).hasInitial
  inferInstance

end TauCeti.CategoryTheory
