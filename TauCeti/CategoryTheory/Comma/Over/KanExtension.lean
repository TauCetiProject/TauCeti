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
import TauCeti.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Pointwise Kan extensions along the opposite of `Over.forget`

For `X : C`, restriction of presheaves from `C` to the slice `Over X` is precomposition
with `(Over.forget X).op`. Its left and right adjoints are given by Kan extensions.

* If `X` is subterminal and the coefficients have an initial object, the left Kan extension
  agrees with the original presheaf on objects over `X` and is initial elsewhere.
* If `C` has binary products, the right Kan extension at `Y` is evaluation at the projection
  `X ⨯ Y ⟶ X`. In a preordered set with binary infima, this is evaluation at `X ⊓ Y`.

## Main results

* `TauCeti.CategoryTheory.overForget_essImage_of_hom`: the essential image of `Over.forget X`
  is downward closed for every `X`.
* `TauCeti.CategoryTheory.hasPointwiseLeftKanExtension_overForget_op` and
  `TauCeti.CategoryTheory.hasPointwiseRightKanExtension_overForget_op` give the respective
  pointwise existence results.
-/

public section

open CategoryTheory Limits

namespace TauCeti.CategoryTheory

universe u v w w'

/-- The essential image of the forgetful functor from a slice is closed under precomposition.
Any object mapping to an object over `X` itself admits a map to `X`. -/
lemma overForget_essImage_of_hom {C : Type u} [Category.{w'} C] (X : C)
    ⦃Y : C⦄ ⦃Z : Over X⦄ (f : Y ⟶ (Over.forget X).obj Z) : (Over.forget X).essImage Y :=
  ⟨Over.mk (f ≫ Z.hom), ⟨Iso.refl _⟩⟩

/-- Presheaves on the slice over a subterminal object have pointwise left Kan extensions
along the opposite forgetful functor if the coefficients have an initial object. -/
instance hasPointwiseLeftKanExtension_overForget_op {C : Type u} [Category.{w'} C]
    (X : C) [(Over.forget X).Full] {D : Type v} [Category.{w} D] [HasInitial D]
    (F : (Over X)ᵒᵖ ⥤ D) : (Over.forget X).op.HasPointwiseLeftKanExtension F :=
  _root_.CategoryTheory.Functor.hasPointwiseLeftKanExtension_op_of_fullyFaithful
    (.ofFullyFaithful (Over.forget X)) (overForget_essImage_of_hom X) F

/-- With binary products, the pointwise right Kan extension along `(Over.forget X).op`
exists and takes at `Y` the value of the presheaf at the projection `X ⨯ Y ⟶ X`. -/
instance hasPointwiseRightKanExtension_overForget_op {C : Type u} [Category.{w'} C]
    [HasBinaryProducts C] (X : C) {D : Type v} [Category.{w} D] (F : (Over X)ᵒᵖ ⥤ D) :
    (Over.forget X).op.HasPointwiseRightKanExtension F := fun Y ↦
  haveI : HasInitial (StructuredArrow Y (Over.forget X).op) :=
    (mkInitialOfLeftAdjoint _ (Over.forgetAdjStar X).op Y).hasInitial
  inferInstance

end TauCeti.CategoryTheory
