/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Strict

/-!
# Horizontal strictness of adjoint squares

When the ambient bicategory is strict, the horizontal generator bicategories of
left-adjoint and right-adjoint squares are strict as well. This includes their
derived unitors and associators, not only associativity and units of the chosen
composition of generators. These instances supply the horizontal strictness
required to extract ordinary double categories from represented adjoint squares.

The left-adjoint result uses the strictly inverse evaluation and inclusion
2-functors. The represented double isomorphism of mates transfers it to the
right-adjoint result, so no separate coherence calculation is needed there.
Vertical strictness, involving the full specified adjunctions, is separate.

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

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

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
