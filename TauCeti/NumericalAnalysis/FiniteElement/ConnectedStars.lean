/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
public import TauCeti.Analysis.Sobolev.LipschitzDomain.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Facet chains and connected stars of a simplicial mesh

The cells meeting a preconnected subset of the open mesh domain can be joined by crossing
facets meeting that subset
(`TauCeti.SimplicialMesh.reflTransGen_sharesFacet_of_isPreconnected`).
In fact the union of the reachable cells has no frontier point in the subset. Such a point
would lie on a facet leading out of the union, by
`TauCeti.SimplicialMesh.exists_facet_of_mem_frontier_iUnion`.

On a Lipschitz domain this gives connected stars even at boundary points
(`TauCeti.SimplicialMesh.hasConnectedStars_of_isLipschitzDomain`). This supplies the geometric
hypothesis for chaining local Scott–Zhang estimates on a mesh, in particular for the Fortin
construction for the MINI and Taylor–Hood elements. A mesh consisting of two triangles
meeting only at a vertex illustrates why some boundary regularity is needed.
-/

public section

open Set Relation

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

/-- Any two closed cells meeting a preconnected subset of the open mesh domain are linked
by a chain of cells whose successive common facets meet that subset. -/
theorem reflTransGen_sharesFacet_of_isPreconnected {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : U ⊆ M.domainOpens) (hc : IsPreconnected U) {i j : Fin M.numCells}
    (hi : (U ∩ (M.cell i).closedInterior).Nonempty)
    (hj : (U ∩ (M.cell j).closedInterior).Nonempty) :
    ReflTransGen (fun a b => M.SharesFacet a b ∧
      (U ∩ ((M.cell a).closedInterior ∩ (M.cell b).closedInterior)).Nonempty) i j := by
  let s := {b | ReflTransGen (fun a b => M.SharesFacet a b ∧
    (U ∩ ((M.cell a).closedInterior ∩ (M.cell b).closedInterior)).Nonempty) i b}
  let A := ⋃ k : s, (M.cell k).closedInterior
  have hdis : Disjoint U (frontier A) := by
    refine disjoint_left.2 fun y hy hyA => ?_
    obtain ⟨k, hk, a, hya, hout⟩ := M.exists_facet_of_mem_frontier_iUnion hyA
    cases he : M.neighborFacet k a with
    | none =>
      have hb := M.neighborFacet_eq_none_iff.1 he
      rw [coe_domainOpens] at hU
      exact (hb.closedInterior_subset_frontier hya).2 (hU hy)
    | some p =>
      obtain ⟨l, b⟩ := p
      apply hout l (M.neighbor_eq_some_of_neighborFacet_eq_some he)
      refine ReflTransGen.tail hk
        ⟨(M.sharesFacet_iff_exists_neighborFacet_eq_some).2 ⟨a, b, he⟩, y, hy, ?_⟩
      rwa [M.closedInterior_inter_eq_of_neighborFacet_eq_some he]
  obtain ⟨x, hx, hxi⟩ := hi
  have hxA : x ∈ A := mem_iUnion.2 ⟨⟨i, .refl⟩, hxi⟩
  have hUA := (hc.subset_interior_or_subset_compl hdis).resolve_right fun h => h hx hxA
  -- A point of the closed target cell inside A can be moved into the open cell inside A.
  obtain ⟨y, hy, hyj⟩ := hj
  rw [← (M.cell j).closure_cellOpen ((M.cell j).cellOpen_nonempty (M.affineSpan_cell_eq_top j))]
    at hyj
  obtain ⟨z, hz, hzj⟩ := mem_closure_iff_nhds.1 hyj A (mem_interior_iff_mem_nhds.1 (hUA hy))
  obtain ⟨k, hzk⟩ := mem_iUnion.1 hz
  rw [(M.cell j).coe_cellOpen_eq_interior (M.affineSpan_cell_eq_top j)] at hzj
  exact (eq_of_mem_interior_of_mem_closedInterior hzj hzk).symm ▸ k.property

/-- A mesh has facet-connected stars if its open domain has preconnected approach regions
at every point. -/
theorem hasConnectedStars_of_isPreconnectedApproachAt
    (hΩ : ∀ x, IsPreconnectedApproachAt (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) x) :
    M.HasConnectedStars := by
  rw [hasConnectedStars_iff]
  intro x i j hi hj
  -- Near x only cells of its star occur.
  have hstar := (locallyFinite_of_finite fun k => (M.cell k).closedInterior).eventually_subset
    (fun k => (M.cell k).isClosed_closedInterior) x
  obtain ⟨N, hN, hsub, hc⟩ := isPreconnectedApproachAt_def.1 (hΩ x) _ hstar
  have hmeet (k : Fin M.numCells) (hk : x ∈ (M.cell k).closedInterior) :
      (((M.domainOpens : Set _) ∩ N) ∩ (M.cell k).closedInterior).Nonempty := by
    rw [← (M.cell k).closure_cellOpen ((M.cell k).cellOpen_nonempty (M.affineSpan_cell_eq_top k))]
      at hk
    obtain ⟨y, hy, hyk⟩ := mem_closure_iff_nhds.1 hk N hN
    exact ⟨y, ⟨M.cellOpen_le_domainOpens k hyk, hy⟩, (M.cell k).cellOpen_subset_closedInterior hyk⟩
  refine ReflTransGen.mono ?_ _ _
    (M.reflTransGen_sharesFacet_of_isPreconnected inter_subset_left hc (hmeet i hi) (hmeet j hj))
  rintro a b ⟨hab, y, hy, ha, hb⟩
  exact ⟨hab, hsub hy.2 ha, hsub hy.2 hb⟩

/-- Every conforming mesh of a Lipschitz domain has facet-connected stars. No shape
regularity or global connectedness of the domain is required. -/
theorem hasConnectedStars_of_isLipschitzDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hΩ : (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain E) :
    M.HasConnectedStars :=
  M.hasConnectedStars_of_isPreconnectedApproachAt hΩ.isPreconnectedApproachAt

end TauCeti.SimplicialMesh
