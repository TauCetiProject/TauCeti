/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary.Vertex
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Ridge
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Vertex
import TauCeti.Geometry.Manifold.Instances.Comap.Basic

/-!
# Boundary points and barycentric support

A point in the realization of a combinatorial manifold maps to a boundary point under a
local homeomorphism into a space charted by a real model with corners exactly when its barycentric
support is a face of the combinatorial boundary. Stellar placement makes the point a vertex, where
the boundary criterion applies in the pulled-back charts. In positive dimension the criterion
amounts to lying in a ridge with exactly one top-dimensional coface. On a surface these ridges are
the edges incident to exactly one triangle.

## Main results

* `IsCombinatorialManifold.isBoundaryPoint_iff_support_mem_manifoldBoundary` detects boundary
  points by their barycentric support.
* `IsCombinatorialManifold.isBoundaryPoint_iff_support_subset_boundary_ridge` detects boundary
  points by incidence with a ridge having one top-dimensional coface.

## References

* The surface calculation compares intrinsic and chart boundary membership. Copyright (c) 2026
  The gpt-lean-low-dimensional-topology authors, released under Apache 2.0.
  [ClosedPantsManifoldBoundary.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/ClosedPantsManifoldBoundary.lean#L70-L78)
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open AbstractSimplicialComplex
open scoped Manifold

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι} {n : ℕ}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {p : Realization K → M}

/-- A local homeomorphism from the realization of a combinatorial manifold sends `x` to a
boundary point exactly when the barycentric support of `x` lies in the combinatorial boundary. -/
theorem IsCombinatorialManifold.isBoundaryPoint_iff_support_mem_manifoldBoundary
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex n)
    (I : ModelWithCorners ℝ E H) (hp : IsLocalHomeomorph p) (x : Realization K) :
    I.IsBoundaryPoint (p x) ↔
      x.val.support ∈ manifoldBoundary K.toPreAbstractSimplicialComplex := by
  obtain ⟨κ, _, L, v, e, hL, he, hsupport⟩ :=
    K.exists_homeomorph_vertex_eq_and_singleton_mem_manifoldBoundary_iff hK x
  let := Classical.decEq κ
  have hpe : IsLocalHomeomorph (p ∘ e) := hp.comp e.isLocalHomeomorph
  let := hpe.chartedSpaceComap (H := H)
  have hboundary : I.IsBoundaryPoint (vertex L v) ↔ I.IsBoundaryPoint (p x) := by
    simp only [ModelWithCorners.isBoundaryPoint_iff, hpe.extChartAt_chartedSpaceComap_apply,
      Function.comp_apply, he]
  exact hboundary.symm.trans ((hL.isBoundaryPoint_vertex_iff I v).trans hsupport)

/-- In positive dimension, the image of `x` is a boundary point exactly when its support is
contained in a ridge that lies in exactly one top-dimensional face. -/
theorem IsCombinatorialManifold.isBoundaryPoint_iff_support_subset_boundary_ridge
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex (n + 1))
    (I : ModelWithCorners ℝ E H) (hp : IsLocalHomeomorph p) (x : Realization K) :
    I.IsBoundaryPoint (p x) ↔
      ∃ σ ∈ K, x.val.support ⊆ σ ∧ σ.card = n + 1 ∧
        {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 2}.ncard = 1 := by
  rw [hK.isBoundaryPoint_iff_support_mem_manifoldBoundary I hp x]
  constructor
  · intro hx
    obtain ⟨σ, hσ, hsub, hcard⟩ :=
      hK.isCombinatorialManifold_manifoldBoundary.isPure.exists_coface hx
    exact ⟨σ, manifoldBoundary_le hσ, hsub, hcard, hK.ncard_cofaces_eq_one hcard hσ⟩
  · rintro ⟨σ, hσ, hsub, hcard, hcount⟩
    have hσbd : σ ∈ manifoldBoundary K.toPreAbstractSimplicialComplex := by
      by_contra hσbd
      have htwo := hK.ncard_cofaces_eq_two hσ hcard hσbd
      exact OfNat.one_ne_ofNat 2 (hcount.symm.trans htwo)
    exact (manifoldBoundary K.toPreAbstractSimplicialComplex).isRelLowerSet_faces.mem_of_le
      hσbd hsub (support_nonempty K x)

end PreAbstractSimplicialComplex
