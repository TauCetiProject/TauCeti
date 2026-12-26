/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.FaceAdjacency
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.Data.Set.PowersetCard
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Connected.ClosedCover

/-!
# Face adjacency of combinatorial manifolds

In dimension zero every pair of distinct cells is adjacent. The top-dimensional cells of a
combinatorial manifold of positive dimension form a locally finite closed cover of its
realization. If the realization is connected, the cover gives chains of
top-dimensional cells that meet at vertices. In dimension one these meetings are already
adjacencies between distinct cells. In higher dimensions, induction in the sphere or ball link of
a common vertex refines such a meeting into a walk across codimension-one faces.

For a connected combinatorial surface, Mathlib's `SimpleGraph.Connected.exists_isTree_le` then
gives a spanning tree of its triangle graph.

## Main declarations

* `AbstractSimplicialComplex.connected_faceAdjacencyGraph`

## References

The PaperLib contributors prove dual connectivity for triangle quotients by puncturing the
realization at its vertices in [`dual_adj_connected`][paperlib-dual], from
[Google DeepMind formal-papers][paperlib] under the [Apache License, Version 2.0][paperlib-license].
The [cellular classification notice][paperlib-notice] records this provenance.
The proof here uses locally finite closed covers of the realization and its vertex links.

[paperlib-dual]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/SurfaceOrientation.lean#L985
[paperlib]: https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642
[paperlib-notice]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/NOTICE.CELLULAR_CLASSIFICATION.md
[paperlib-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/LICENSE
-/

public section

open Finset Metric Set PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι]

private abbrev SubcomplexCell (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) (n : ℕ) :=
  {c : RealizationCell K n // c.val.val ∈ P}

private abbrev subcomplexFaceAdjacencyGraph (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) (n : ℕ) : SimpleGraph (SubcomplexCell K P n) :=
  (K.faceAdjacencyGraph n).comap Subtype.val

variable {K : AbstractSimplicialComplex ι} {P : PreAbstractSimplicialComplex ι} {n : ℕ}

private theorem locallyFinite_faceRanges (h : IsCombinatorialManifold P n) :
    LocallyFinite (fun c : SubcomplexCell K P n ↦ range (faceInclusion K c.val.val)) := by
  intro x
  obtain ⟨v, hv⟩ := K.exists_mem_openStarRealization x
  refine ⟨_, (K.isOpen_openStarRealization v).mem_nhds hv, ?_⟩
  have hvertices : Function.Injective (fun c : SubcomplexCell K P n ↦ c.val.val.val) :=
    fun _ _ he ↦ Subtype.ext (RealizationCell.ext he)
  let vertices : SubcomplexCell K P n ↪ Finset ι :=
    ⟨fun c ↦ c.val.val.val, hvertices⟩
  refine ((h.finite_faces_closedStar v).preimage_embedding vertices).subset ?_
  rintro c ⟨y, hy, hyv⟩
  have hvc := (mem_range_faceInclusion_iff K c.val.val y).mp hy
    (K.mem_openStarRealization_iff_mem_support.mp hyv)
  have hstar : c.val.val.val ∈ closedStar P {v} :=
    mem_closedStar.mpr ⟨c.property, by
      simpa only [Finset.union_singleton, Finset.insert_eq_of_mem hvc] using c.property⟩
  simpa only [Set.mem_preimage, vertices, Function.Embedding.coeFn_mk,
    PreAbstractSimplicialComplex.mem_faces] using hstar

private theorem preconnected_subcomplexFaceAdjacencyGraph_of_overlap
    (hPK : P ≤ K.toPreAbstractSimplicialComplex) (h : IsCombinatorialManifold P n)
    (hc : IsPreconnected {x : Realization K | x.val.support ∈ P})
    (hreach : ∀ a b : SubcomplexCell K P n, (a.val.val.val ∩ b.val.val.val).Nonempty →
      (subcomplexFaceAdjacencyGraph K P n).Reachable a b) :
    (subcomplexFaceAdjacencyGraph K P n).Preconnected := by
  intro a b
  let U (c : SubcomplexCell K P n) := range (faceInclusion K c.val.val)
  have hcover : (⋃ c, U c) = {x : Realization K | x.val.support ∈ P} := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, y, rfl⟩ := mem_iUnion.mp hx
      exact support_faceInclusion_mem hPK c.property y
    · intro hx
      obtain ⟨σ, hσ, hsub, hcard⟩ := h.isPure.exists_coface hx
      exact mem_iUnion.mpr ⟨⟨⟨⟨σ, hPK hσ⟩, hcard⟩, hσ⟩,
        (mem_range_faceInclusion_iff K _ x).2 hsub⟩
  have hne (c : SubcomplexCell K P n) : (U c).Nonempty :=
    ⟨c.val.barycenter, (mem_range_faceInclusion_iff K c.val.val _).mpr
      c.val.support_barycenter.subset⟩
  have hUnion : IsPreconnected (⋃ c, U c) := hcover.symm ▸ hc
  refine hUnion.reachable_of_iUnion_of_isClosed id (locallyFinite_faceRanges h)
    (fun c ↦ (isClosedEmbedding_faceInclusion K c.val.val).isClosed_range) ?_ (hne a) (hne b)
  rintro c d ⟨x, hx, hy⟩
  obtain ⟨v, hv⟩ := support_nonempty K x
  exact hreach c d ⟨v, Finset.mem_inter.mpr
    ⟨(mem_range_faceInclusion_iff K c.val.val x).mp hx hv,
      (mem_range_faceInclusion_iff K d.val.val x).mp hy hv⟩⟩

private def adjoinLinkVertex (hPK : P ≤ K.toPreAbstractSimplicialComplex) (v : ι)
    (c : SubcomplexCell K (link P {v}) n) : SubcomplexCell K P (n + 1) :=
  have hc := (mem_link.mp c.property).2
  have hface : insert v c.val.val.val ∈ P := by
    simpa only [Finset.union_singleton] using hc.2
  ⟨⟨⟨_, hPK hface⟩, by rw [card_insert_of_notMem (disjoint_singleton_right.mp hc.1),
    c.val.property]⟩, hface⟩

private theorem adjoinLinkVertex_val (hPK : P ≤ K.toPreAbstractSimplicialComplex) (v : ι)
    (c : SubcomplexCell K (link P {v}) n) :
    (adjoinLinkVertex hPK v c).val.val.val = insert v c.val.val.val :=
  rfl

private def eraseLinkVertex (hPK : P ≤ K.toPreAbstractSimplicialComplex) {v : ι}
    (c : SubcomplexCell K P (n + 1)) (hv : v ∈ c.val.val.val) :
    SubcomplexCell K (link P {v}) n :=
  have hcard : (c.val.val.val.erase v).card = n + 1 := by
    rw [card_erase_of_mem hv, c.val.property, Nat.add_sub_cancel]
  have hface := erase_mem_link_singleton c.property hv
    (card_pos.mp (hcard.trans_gt (Nat.zero_lt_succ n)))
  ⟨⟨⟨_, hPK (link_le hface)⟩, hcard⟩, hface⟩

private theorem eraseLinkVertex_val (hPK : P ≤ K.toPreAbstractSimplicialComplex) {v : ι}
    (c : SubcomplexCell K P (n + 1)) (hv : v ∈ c.val.val.val) :
    (eraseLinkVertex hPK c hv).val.val.val = c.val.val.val.erase v :=
  rfl

private theorem adjoin_eraseLinkVertex (hPK : P ≤ K.toPreAbstractSimplicialComplex) {v : ι}
    (c : SubcomplexCell K P (n + 1)) (hv : v ∈ c.val.val.val) :
    adjoinLinkVertex hPK v (eraseLinkVertex hPK c hv) = c := by
  apply Subtype.ext
  apply RealizationCell.ext
  rw [adjoinLinkVertex_val, eraseLinkVertex_val, Finset.insert_erase hv]

private theorem preconnected_subcomplexFaceAdjacencyGraph (K : AbstractSimplicialComplex ι)
    (n : ℕ) {P : PreAbstractSimplicialComplex ι}
    (hPK : P ≤ K.toPreAbstractSimplicialComplex) (h : IsCombinatorialManifold P (n + 1))
    (hc : IsPreconnected {x : Realization K | x.val.support ∈ P}) :
    (subcomplexFaceAdjacencyGraph K P (n + 1)).Preconnected := by
  induction n generalizing P with
  | zero =>
    apply preconnected_subcomplexFaceAdjacencyGraph_of_overlap hPK h hc
    intro a b hab
    rcases eq_or_ne a b with rfl | hne
    · exact .rfl
    · exact (SimpleGraph.comap_adj.mpr ((K.faceAdjacencyGraph_one_adj a.val b.val).mpr
        ⟨fun he ↦ hne (Subtype.ext he), hab⟩)).reachable
  | succ n ih =>
    apply preconnected_subcomplexFaceAdjacencyGraph_of_overlap hPK h hc
    rintro a b ⟨v, hv⟩
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hv
    let L := link P {v}
    have hLK : L ≤ K.toPreAbstractSimplicialComplex := link_le.trans hPK
    have hL : IsCombinatorialManifold L (n + 1) := by
      simpa only [Finset.card_singleton, Nat.add_sub_cancel] using
        h.isCombinatorialManifold_link ({v} : Finset ι)
    have hconn : IsPreconnected {x : Realization K | x.val.support ∈ L} := by
      refine (isConnected_iff_connectedSpace.mpr ?_).isPreconnected
      rcases (isCombinatorialManifold_succ_iff (n := n + 1)).mp h
        (singleton_mem_of_mem a.property ha) with hs | hball
      · obtain ⟨e⟩ := hs.nonempty_homeomorph_sphere hLK
        exact e.connectedSpace_iff.mpr inferInstance
      · obtain ⟨e⟩ := hball.nonempty_homeomorph_closedBall hLK
        exact e.connectedSpace_iff.mpr
          (isConnected_iff_connectedSpace.mp (isConnected_closedBall zero_le_one))
    let lift : subcomplexFaceAdjacencyGraph K L (n + 1) →g
        subcomplexFaceAdjacencyGraph K P (n + 2) := {
      toFun := adjoinLinkVertex hPK v
      map_rel' := by
        intro c d hadj
        simp only [subcomplexFaceAdjacencyGraph, SimpleGraph.comap_adj,
          faceAdjacencyGraph_adj] at hadj ⊢
        have hv' : v ∉ c.val.val.val ∩ d.val.val.val :=
          fun hv' ↦ disjoint_singleton_right.mp (mem_link.mp c.property).2.1
            (Finset.mem_inter.mp hv').1
        rw [adjoinLinkVertex_val, adjoinLinkVertex_val, ← Finset.insert_inter_distrib,
          card_insert_of_notMem hv', hadj] }
    have hreach := (ih hLK hL hconn (eraseLinkVertex hPK a ha) (eraseLinkVertex hPK b hb)).map lift
    simpa only [lift, RelHom.coeFn_mk, adjoin_eraseLinkVertex] using hreach

/-- The graph on the top-dimensional cells of a combinatorial manifold with connected realization
is connected. This includes manifolds with boundary. -/
theorem connected_faceAdjacencyGraph (K : AbstractSimplicialComplex ι) {n : ℕ}
    [ConnectedSpace (Realization K)]
    (h : IsCombinatorialManifold K.toPreAbstractSimplicialComplex n) :
    (K.faceAdjacencyGraph n).Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨?_, ?_⟩
  · cases n with
    | zero =>
      intro a b
      rcases eq_or_ne a b with rfl | hne
      · exact .rfl
      · have hst : (⟨a.val.val, a.property⟩ : Set.powersetCard ι 1) ≠ ⟨b.val.val, b.property⟩ :=
          fun heq ↦ hne (RealizationCell.ext (Subtype.mk.inj heq))
        exact ((K.faceAdjacencyGraph_adj 0 a b).mpr
          (Nat.lt_one_iff.mp (Set.powersetCard.card_inter_lt_of_ne hst))).reachable
    | succ m =>
      intro a b
      have hconn :
          IsPreconnected
            {x : Realization K | x.val.support ∈ K.toPreAbstractSimplicialComplex} := by
        simpa only [mem_toPreAbstractSimplicialComplex, support_mem, Set.ofPred_true] using
          (isPreconnected_univ : IsPreconnected (Set.univ : Set (Realization K)))
      have hpre := preconnected_subcomplexFaceAdjacencyGraph K m le_rfl h hconn
      exact (hpre ⟨a, a.val.property⟩ ⟨b, b.val.property⟩).map
        (SimpleGraph.Hom.comap Subtype.val (K.faceAdjacencyGraph (m + 1)))
  · obtain ⟨x⟩ : Nonempty (Realization K) := inferInstance
    obtain ⟨σ, hσ, -, hcard⟩ := h.isPure.exists_coface (support_mem K x)
    exact ⟨⟨⟨σ, hσ⟩, hcard⟩⟩

end AbstractSimplicialComplex
