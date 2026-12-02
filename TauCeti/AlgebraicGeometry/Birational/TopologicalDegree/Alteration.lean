/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
public import TauCeti.AlgebraicGeometry.Morphisms.Alteration.GenericFiniteness

/-!
# Proper morphisms of nonzero topological degree are alterations

A dominant morphism `g : X ⟶ Y` of integral schemes with `e(g) ≠ 0` has finite pullback of
rational functions `g^* : K(Y) → K(X)`
(`AlgebraicGeometry.Scheme.Hom.finite_functionFieldMap_of_topologicalDegree_ne_zero`). If `g` is
moreover proper, generic finiteness
(`AlgebraicGeometry.Scheme.Hom.isAlteration_of_isIntegral_functionFieldMap`) makes it an
alteration.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isAlteration_of_topologicalDegree_ne_zero`: a proper dominant
  morphism of integral schemes of nonzero topological degree is an alteration.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- **Proper morphisms of nonzero topological degree are alterations.** A proper dominant morphism
`g : X ⟶ Y` of integral schemes with `e(g) ≠ 0` is finite over a nonempty open of `Y`. -/
theorem isAlteration_of_topologicalDegree_ne_zero (g : X ⟶ Y) [IsProper g] [IsDominant g]
    (h : g.toRationalMap.topologicalDegree ≠ 0) : IsAlteration g :=
  g.isAlteration_of_isIntegral_functionFieldMap
    (.of_finite (g.finite_functionFieldMap_of_topologicalDegree_ne_zero h))

end AlgebraicGeometry.Scheme.Hom
