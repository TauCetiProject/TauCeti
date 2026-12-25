/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Connected.Basic

/-!
# Face adjacency of triangulated surfaces

In positive dimensions, the face adjacency graph joins cells along a common codimension-one face.
On a finite combinatorial surface with connected realization, the graph on triangles is connected.
A chain of closed triangles meeting at vertices can be refined to a chain across edges because
each vertex link is a circle or a closed interval. Mathlib's
`SimpleGraph.Connected.exists_isTree_le` then gives a spanning tree of the triangle graph.

## Main declarations

* `AbstractSimplicialComplex.faceAdjacencyGraph`
* `AbstractSimplicialComplex.connected_faceAdjacencyGraph_two`

## References

The PaperLib contributors prove dual connectivity for triangle quotients by puncturing the
realization at its vertices in [`dual_adj_connected`][paperlib-dual], from
[Google DeepMind formal-papers][paperlib] under the [Apache License, Version 2.0][paperlib-license].
The [cellular classification notice][paperlib-notice] records this provenance.
The proof here uses finite closed covers of the realization and its vertex links.

[paperlib-dual]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/SurfaceOrientation.lean#L985
[paperlib]: https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642
[paperlib-notice]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/NOTICE.CELLULAR_CLASSIFICATION.md
[paperlib-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/LICENSE
-/

public section

open Finset Metric Set PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι]

/-- The graph on the `n`-cells of `K` whose adjacent cells have exactly `n` common vertices. -/
def faceAdjacencyGraph (K : AbstractSimplicialComplex ι) (n : ℕ) :
    SimpleGraph (RealizationCell K n) where
  Adj a b := (a.val.val ∩ b.val.val).card = n
  symm.symm a b h := by rwa [Finset.inter_comm]
  loopless.irrefl a := by simp [a.property]

/-- Adjacency is detected by the cardinality of the intersection of the vertex sets. -/
theorem faceAdjacencyGraph_adj (K : AbstractSimplicialComplex ι) (n : ℕ)
    (a b : RealizationCell K n) :
    (K.faceAdjacencyGraph n).Adj a b ↔ (a.val.val ∩ b.val.val).card = n :=
  Iff.rfl

private theorem reachable_of_isPreconnected_iUnion
    {I X V : Type*} [Finite I] [TopologicalSpace X] {G : SimpleGraph V}
    (f : I → V) (U : I → Set X) (hclosed : ∀ i, IsClosed (U i))
    (hne : ∀ i, (U i).Nonempty) (hc : IsPreconnected (⋃ i, U i))
    (hreach : ∀ i j, (U i ∩ U j).Nonempty → G.Reachable (f i) (f j))
    (i j : I) : G.Reachable (f i) (f j) := by
  have hchain := hc.transGen_of_iUnion_of_isClosed (locallyFinite_of_finite U)
    hclosed i j (hne i) (hne j)
  induction hchain with
  | single hij => exact hreach _ _ hij
  | tail _ hkj ih => exact ih.trans (hreach _ _ hkj)

variable {K : AbstractSimplicialComplex ι}

private theorem reachable_of_isPure [Finite ι]
    {P : PreAbstractSimplicialComplex ι} {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (hPK : P ≤ K.toPreAbstractSimplicialComplex) (hP : P.IsPure n)
    (hc : IsPreconnected {x : Realization K | x.val.support ∈ P})
    (f : {c : RealizationCell K n // c.val.val ∈ P} → V)
    (hreach : ∀ a b, (a.val.val.val ∩ b.val.val.val).Nonempty → G.Reachable (f a) (f b))
    (a b : {c : RealizationCell K n // c.val.val ∈ P}) : G.Reachable (f a) (f b) := by
  let U (c : {c : RealizationCell K n // c.val.val ∈ P}) :=
    range (faceInclusion K c.val.val)
  have hcover : (⋃ c, U c) = {x : Realization K | x.val.support ∈ P} := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, y, rfl⟩ := mem_iUnion.mp hx
      exact support_faceInclusion_mem hPK c.property y
    · intro hx
      obtain ⟨σ, hσ, hsub, hcard⟩ := hP.exists_coface hx
      exact mem_iUnion.mpr ⟨⟨⟨⟨σ, hPK hσ⟩, hcard⟩, hσ⟩,
        (mem_range_faceInclusion_iff K _ x).2 hsub⟩
  refine reachable_of_isPreconnected_iUnion f U
    (fun c ↦ (isClosedEmbedding_faceInclusion K c.val.val).isClosed_range) ?_
    (hcover.symm ▸ hc) ?_ a b
  · intro c
    obtain ⟨x, hx⟩ := exists_support_eq c.val.val.property
    exact ⟨x, (mem_range_faceInclusion_iff K c.val.val x).2 hx.subset⟩
  · rintro c d ⟨x, hx, hy⟩
    obtain ⟨v, hv⟩ := support_nonempty K x
    exact hreach c d ⟨v, mem_inter.mpr
      ⟨(mem_range_faceInclusion_iff K c.val.val x).1 hx hv,
        (mem_range_faceInclusion_iff K d.val.val x).1 hy hv⟩⟩

private def adjoinLinkVertex (v : ι)
    (e : {c : RealizationCell K 1 // c.val.val ∈ link K.toPreAbstractSimplicialComplex {v}}) :
    RealizationCell K 2 :=
  let he := (mem_link.mp e.property).2
  ⟨⟨insert v e.val.val.val, mem_toPreAbstractSimplicialComplex.mp (by
    simpa only [Finset.union_singleton] using he.2)⟩, by
    rw [card_insert_of_notMem (disjoint_singleton_right.mp he.1), e.val.property]⟩

private theorem reachable_faceAdjacencyGraph_two_of_common_vertex [Finite ι]
    (h : IsCombinatorialManifold K.toPreAbstractSimplicialComplex 2) {v : ι}
    {a b : RealizationCell K 2} (ha : v ∈ a.val.val) (hb : v ∈ b.val.val) :
    (K.faceAdjacencyGraph 2).Reachable a b := by
  let L := link K.toPreAbstractSimplicialComplex {v}
  have hLK : L ≤ K.toPreAbstractSimplicialComplex := link_le
  have hPure : L.IsPure 1 := by
    simpa using h.isPure.link (σ := ({v} : Finset ι))
  have hv := K.singleton_mem v
  have hc : IsPreconnected {x : Realization K | x.val.support ∈ L} := by
    refine (isConnected_iff_connectedSpace.mpr ?_).isPreconnected
    rcases (isCombinatorialManifold_succ_iff (n := 1)).mp h hv with hs | hb
    · obtain ⟨e⟩ := hs.nonempty_homeomorph_sphere hLK
      exact e.connectedSpace_iff.mpr inferInstance
    · obtain ⟨e⟩ := hb.nonempty_homeomorph_closedBall hLK
      exact e.connectedSpace_iff.mpr
        (isConnected_iff_connectedSpace.mp (isConnected_closedBall zero_le_one))
  let E := {e : RealizationCell K 1 // e.val.val ∈ L}
  let G := (K.faceAdjacencyGraph 1).comap (Subtype.val : E → RealizationCell K 1)
  let lift : G →g K.faceAdjacencyGraph 2 := {
    toFun := adjoinLinkVertex v
    map_rel' := by
      intro c d hadj
      have hi := (faceAdjacencyGraph_adj K 1 c.val d.val).mp (SimpleGraph.comap_adj.mp hadj)
      have hv' : v ∉ c.val.val.val ∩ d.val.val.val :=
        fun hv' ↦ disjoint_singleton_right.mp (mem_link.mp c.property).2.1 (mem_inter.mp hv').1
      change (insert v c.val.val.val ∩ insert v d.val.val.val).card = 2
      rw [← Finset.insert_inter_distrib, card_insert_of_notMem hv', hi] }
  have hreach (c d : E) (hcd : (c.val.val.val ∩ d.val.val.val).Nonempty) : G.Reachable c d := by
    obtain rfl | hne := eq_or_ne c d
    · exact .rfl
    have hss : c.val.val.val ∩ d.val.val.val ⊂ c.val.val.val := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun he ↦ hne ?_⟩
      have hsub : c.val.val.val ⊆ d.val.val.val := by
        rw [← he]
        exact Finset.inter_subset_right
      exact Subtype.ext (RealizationCell.ext (Finset.eq_of_subset_of_card_le hsub
        (by rw [c.val.property, d.val.property])))
    have hlt : (c.val.val.val ∩ d.val.val.val).card < 2 := by
      simpa only [c.val.property] using Finset.card_lt_card hss
    apply SimpleGraph.Adj.reachable
    exact (SimpleGraph.comap_adj.trans (faceAdjacencyGraph_adj K 1 c.val d.val)).2
      (le_antisymm (Nat.le_of_lt_succ hlt) (one_le_card.mpr hcd))
  let opposite (c : RealizationCell K 2) (hcv : v ∈ c.val.val) : E :=
    have hcard : (c.val.val.erase v).card = 2 := by rw [card_erase_of_mem hcv, c.property]
    have hm : c.val.val.erase v ∈ L :=
      erase_mem_link_singleton c.val.property hcv (card_pos.mp (by simp [hcard]))
    ⟨⟨⟨_, hLK hm⟩, hcard⟩, hm⟩
  have hlift (c : RealizationCell K 2) (hcv : v ∈ c.val.val) :
      lift (opposite c hcv) = c := RealizationCell.ext (insert_erase hcv)
  simpa only [id_eq, hlift] using (reachable_of_isPure hLK hPure hc id hreach
    (opposite a ha) (opposite b hb)).map lift

/-- The triangle adjacency graph of a connected finite combinatorial surface is connected.
This includes surfaces with boundary. -/
theorem connected_faceAdjacencyGraph_two (K : AbstractSimplicialComplex ι) [Finite ι]
    [ConnectedSpace (Realization K)]
    (h : IsCombinatorialManifold K.toPreAbstractSimplicialComplex 2) :
    (K.faceAdjacencyGraph 2).Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨?_, ?_⟩
  · intro a b
    have hconn :
        IsPreconnected {x : Realization K | x.val.support ∈ K.toPreAbstractSimplicialComplex} := by
      simpa only [mem_toPreAbstractSimplicialComplex, support_mem, Set.ofPred_true] using
        (isPreconnected_univ : IsPreconnected (Set.univ : Set (Realization K)))
    refine reachable_of_isPure le_rfl h.isPure hconn Subtype.val
      (fun c d ⟨v, hv⟩ ↦ ?_) ⟨a, a.val.property⟩ ⟨b, b.val.property⟩
    exact reachable_faceAdjacencyGraph_two_of_common_vertex h
      (mem_inter.mp hv).1 (mem_inter.mp hv).2
  · obtain ⟨x⟩ : Nonempty (Realization K) := inferInstance
    obtain ⟨σ, hσ, -, hcard⟩ := h.isPure.exists_coface (support_mem K x)
    exact ⟨⟨⟨σ, hσ⟩, hcard⟩⟩

end AbstractSimplicialComplex
