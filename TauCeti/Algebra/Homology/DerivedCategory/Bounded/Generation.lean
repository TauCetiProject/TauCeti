/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Heart
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded

/-!
# Generation by cohomology objects

A cohomologically bounded complex is an iterated extension of its cohomology objects
placed in the corresponding degrees. In particular, degree-zero stalks generate the
bounded part of the unbounded derived category under shifts and extensions.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

variable (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
  [P.IsTriangulatedClosed₂]

/-- If all cohomology objects, placed in their degrees, belong to a class closed under
extensions and isomorphisms, then so does the bounded complex. -/
lemma _root_.CategoryTheory.ObjectProperty.prop_of_bounded_of_homology
    {X : DerivedCategory C} (hX : TStructure.t.bounded X)
    (h : ∀ i : ℤ, P ((singleFunctor C i).obj ((homologyFunctor C i).obj X))) : P X := by
  apply TStructure.t.prop_of_bounded_of_truncGELT P hX
  exact fun i ↦ P.prop_of_iso (truncGETruncLTIsoSingleFunctor X i).symm (h i)

/-- The thick closure of the degree-zero stalks contains every bounded object. -/
lemma _root_.TauCeti.DerivedCategory.bounded_le_triangEnvelope_singleFunctor :
    (TStructure.t (C := C)).bounded ≤ (singleFunctor C 0).essImage.triangEnvelope := by
  rw [essImage_singleFunctor_zero]
  exact TStructure.t.bounded_le_triangEnvelope_heart

end DerivedCategory
