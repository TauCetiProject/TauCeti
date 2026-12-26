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

The open star of a vertex is homotopy equivalent to the realization of the full subcomplex on
that vertex, which is a point. The interior inclusion of the star induces an equivalence of
fundamental groupoids, so the intersection of the star with the manifold interior is simply
connected.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 3 (full subcomplexes and simplicial neighbourhoods).
-/

public section

open Set

namespace AbstractSimplicialComplex

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- Every open vertex star of an abstract simplicial realization is contractible. -/
theorem contractibleSpace_openStarRealization (v : ι) :
    ContractibleSpace (K.openStarRealization v) := by
  classical
  let L := K.restrict ({v} : Set ι)
  let : Unique (Realization L) :=
    { default := vertex L default
      uniq x := Realization.eq_vertex_of_support_eq L x <| by
        simpa only [Finset.univ_unique] using (support_nonempty L x).eq_univ }
  rw [← K.openStarRealizationSet_singleton v]
  exact (K.openStarHomotopyEquiv {v}).contractibleSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [ChartedSpace H (Realization K)]

/-- The intersection of an open vertex star with the manifold interior is simply connected,
including when the vertex lies on the boundary. -/
theorem simplyConnectedSpace_interior_openStarRealization (I : ModelWithCorners ℝ E H) (v : ι) :
    SimplyConnectedSpace ↥(I.interior (Realization K) ∩ K.openStarRealization v) := by
  let u : TopologicalSpace.Opens (Realization K) :=
    ⟨K.openStarRealization v, K.isOpen_openStarRealization v⟩
  let : ContractibleSpace u := K.contractibleSpace_openStarRealization v
  have hInterior : SimplyConnectedSpace (I.interior u) :=
    ⟨(SimplyConnectedSpace.equiv_unit (X := u)).map
      (fun e ↦ (I.interiorFundamentalGroupoidEquivalence u).trans e)⟩
  have hImage : Subtype.val '' I.interior u =
      I.interior (Realization K) ∩ K.openStarRealization v := by
    rw [I.interior_open (u := u), image_preimage_eq_inter_range, Subtype.range_coe]
    rfl
  rw [← hImage]
  exact (Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mpr hInterior).simplyConnectedSpace

end AbstractSimplicialComplex
