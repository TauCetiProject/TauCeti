/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The derived triangle of a degreewise split short exact sequence

A choice of splittings in each degree gives a connecting map on cochain complexes.
The triangle with this map as its third arrow is distinguished in the derived category.
We apply Joël Riou's `CochainComplex.trianglehOfDegreewiseSplit_distinguished` from Mathlib to
the quotient functor from the homotopy category to the derived category.
-/

public section

open CategoryTheory Pretriangulated HomologicalComplex CochainComplex

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The triangle of a short exact sequence of cochain complexes that is split in each degree is
distinguished in the derived category. -/
theorem mapTriangle_triangleOfDegreewiseSplit_distinguished
    (S : ShortComplex (CochainComplex C ℤ)) (σ : ∀ n, (S.map (eval C _ n)).Splitting) :
    Q.mapTriangle.obj (triangleOfDegreewiseSplit S σ) ∈ distTriang _ := by
  exact isomorphic_distinguished _
    (Qh.map_distinguished _ (trianglehOfDegreewiseSplit_distinguished S σ)) _
    ((Functor.mapTriangleIso (quotientCompQhIso C)).symm.app _ ≪≫
      (Functor.mapTriangleCompIso (HomotopyCategory.quotient C _) Qh).app _)

end DerivedCategory
