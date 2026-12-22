/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Strict
public import TauCeti.CategoryTheory.Bicategory.Adj.Strict
import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Bicategory

/-!
# Strictness of represented adjoint squares

When the ambient bicategory is strict, both the horizontal and vertical generator
bicategories of left-adjoint and right-adjoint squares are strict as well. This includes
their derived unitors and associators, not only associativity and units of the chosen
composition of generators. Together these instances supply the strictness
hypotheses required to extract ordinary double categories from represented adjoint squares.

Both left-adjoint strictness instances use the strictly inverse evaluation and
inclusion 2-functors identifying the horizontal generator bicategory with `B` and the
vertical generator bicategory with `Co (Adj B)`, the 2-cell dual of the bicategory of
specified adjunctions (whose strictness comes from `Adj.instStrict` and `Co.instStrict`).
The represented double isomorphism of mates transfers both instances to right-adjoint
squares, so no separate coherence calculation is needed there.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category
  Seminar, Lecture Notes in Mathematics **420** (1974), Proposition 2.2.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Example 3.10.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B] [Bicategory.Strict B]

namespace leftAdjointDoubleCategory

/-- The horizontal generator bicategory of left-adjoint squares is strict whenever
the ambient bicategory is strict, including the derived coherence isomorphisms. -/
instance horizontalRepresentation_strict :
    Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory :=
  (generatorEvaluation B).strict_of_comp_eq_id (generatorInclusion B)
    (generatorEvaluation_comp_generatorInclusion B)

/-- The horizontal part of the bundled left-adjoint representation is strict. -/
instance representation_horizontal_strict :
    Bicategory.Strict (representation B).horizontal.GeneratorBicategory := by
  rw [representation_horizontal]
  infer_instance

/-- The vertical generator bicategory of left-adjoint squares is strict when the
ambient bicategory is strict: composition of full specified adjunctions is strictly
unital and associative, and the derived unitors and associators are equality isomorphisms. -/
instance verticalRepresentation_strict :
    Bicategory.Strict (verticalRepresentation B).GeneratorBicategory :=
  (verticalGeneratorEvaluation B).strict_of_comp_eq_id (verticalGeneratorInclusion B)
    (verticalGeneratorEvaluation_comp_verticalGeneratorInclusion B)

/-- The vertical part of the bundled left-adjoint representation is strict. -/
instance representation_vertical_strict :
    Bicategory.Strict (representation B).vertical.GeneratorBicategory := by
  rw [representation_vertical]
  infer_instance

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

/-- The vertical part of the bundled right-adjoint representation is strict, including
composition of full specified adjunctions and the derived coherence isomorphisms. -/
instance representation_vertical_strict :
    Bicategory.Strict (representation B).vertical.GeneratorBicategory :=
  (representedMatesDoubleIso B).vertical_strict_iff.mp inferInstance

/-- The standalone vertical representation of right-adjoint squares is strict. -/
instance verticalRepresentation_strict :
    Bicategory.Strict (verticalRepresentation B).GeneratorBicategory := by
  rw [← representation_vertical]
  infer_instance

/-- The represented mates isomorphism transfers horizontal strictness to the
bundled right-adjoint representation, including all its derived coherence. -/
instance representation_horizontal_strict :
    Bicategory.Strict (representation B).horizontal.GeneratorBicategory :=
  (representedMatesDoubleIso B).horizontal_strict_iff.mp inferInstance

/-- The horizontal generator bicategory of right-adjoint squares is strict whenever
the ambient bicategory is strict. -/
instance horizontalRepresentation_strict :
    Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory := by
  rw [← representation_horizontal]
  infer_instance

end rightAdjointDoubleCategory

end TauCeti.Bicategory
