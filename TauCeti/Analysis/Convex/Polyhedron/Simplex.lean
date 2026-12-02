/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Simplices are convex polyhedra

The convex hull of an affinely independent family in a finite-dimensional real topological
vector space is a convex polyhedron. This includes simplices of positive codimension.
Consequently the simplices of a geometric simplicial complex can serve as the polyhedral cells
of a piecewise-affine map.

An affinely independent set in finite dimension is finite, so this is a special case of
`Set.Finite.isConvexPolyhedron_convexHull`.
-/

public section

open Set
open TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

namespace AffineIndependent

/-- An affinely independent set in a finite-dimensional real topological vector space spans a
convex polyhedron. No assumption that its affine span is the whole ambient space is needed. -/
theorem isConvexPolyhedron_convexHull {s : Set E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) : IsConvexPolyhedron (convexHull ℝ s) :=
  ((finiteDimensional_iff_setFinite ℝ hs).1 inferInstance).isConvexPolyhedron_convexHull

end AffineIndependent
