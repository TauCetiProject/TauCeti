/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.HomotopyEquiv
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Geometry.Manifold.Boundary.FundamentalGroupoid
import Mathlib.Tactic.TypeStar

/-!
# Simply connected interior vertex stars

The open star of a vertex is contractible. Its intersection with the manifold interior is
simply connected by `ModelWithCorners.simplyConnectedSpace_interior_inter_opens`.
Path transport then extends an orientation germ at an interior point uniquely over this
intersection, supplying the local orientations for gluing by subdivision transport.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 3 (full subcomplexes and simplicial neighbourhoods).
-/

public section

namespace AbstractSimplicialComplex

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [ChartedSpace H (Realization K)]

/-- The intersection of an open vertex star with the manifold interior is simply connected,
including when the vertex lies on the boundary. -/
theorem simplyConnectedSpace_interior_inter_openStarRealization
    (I : ModelWithCorners ℝ E H) (v : ι) :
    SimplyConnectedSpace ↥(I.interior (Realization K) ∩ K.openStarRealization v) := by
  let u : TopologicalSpace.Opens (Realization K) :=
    ⟨K.openStarRealization v, K.isOpen_openStarRealization v⟩
  let : ContractibleSpace u := K.contractibleSpace_openStarRealization v
  exact I.simplyConnectedSpace_interior_inter_opens u

end AbstractSimplicialComplex
