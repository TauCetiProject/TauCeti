/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.SimpleGraph.Subgraph
public import TauCeti.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Order.Zorn
import TauCeti.Combinatorics.Graph.Matching.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Data.Set.Card

/-!
# Maximal matchings, maximum matchings, the matching number, and vertex-cover duality

This file develops the basic extremal theory of matchings on a simple graph `G`, parallel to
Mathlib's `SimpleGraph.vertexCoverNum`:

* A subgraph is a maximal matching if and only if it is a matching whose vertex set covers every
  edge of `G` (`SimpleGraph.Subgraph.maximal_isMatching_iff`).
* Every matching `M` has twice as many vertices as edges in both `ℕ∞` and `ℕ`
  (`SimpleGraph.Subgraph.IsMatching.encard_verts`, `SimpleGraph.Subgraph.IsMatching.ncard_verts`),
  and at most as many edges as the vertices in any vertex cover `C`
  (`SimpleGraph.Subgraph.IsMatching.encard_edgeSet_le_encard_of_isVertexCover`).
* In a bipartite graph with sides `L` and `R`, the matched vertices in `L` are in bijection with
  the edges of `M` (`SimpleGraph.Subgraph.IsMatching.encard_verts_inter_left`,
  `SimpleGraph.Subgraph.IsMatching.ncard_verts_inter_left`), characterizing when `M` saturates a
  finite side `L` (`SimpleGraph.Subgraph.IsMatching.verts_superset_iff_encard_edgeSet_eq`,
  `SimpleGraph.Subgraph.IsMatching.verts_superset_iff_ncard_edgeSet_eq`).
* A graph on an odd number of vertices has no perfect matching
  (`SimpleGraph.ncard_isPerfectMatching_eq_zero_of_odd`).
* Matchings pull back along an embedding when the neighbours of its image stay in its range
  (`SimpleGraph.Subgraph.IsMatching.comap`). Hence the matchings of a disjoint sum `G ⊕g H` are the
  pairs of matchings of `G` and `H` (`SimpleGraph.isMatching_subgraphSumEquiv_symm_iff`), and the
  matchings of an induced graph `G.induce s` are the matchings of `G` with vertices in `s`
  (`SimpleGraph.isMatching_subgraphInduceEquiv_iff`). These are packaged as the equivalences
  `SimpleGraph.matchingSumEquiv` and `SimpleGraph.matchingInduceEquiv` between types of matchings.
* For `G₁ ≤ G₂`, the matchings of `G₁` are matchings of `G₂`
  (`SimpleGraph.isMatching_subgraphEquivOfLE_iff`). The matchings of `G.deleteIncidenceSet a` are
  the matchings of `G` missing `a`
  (`SimpleGraph.Subgraph.IsMatching.notMem_verts_deleteIncidenceSet`,
  `SimpleGraph.Subgraph.IsMatching.exists_isMatching_deleteIncidenceSet`,
  `SimpleGraph.Subgraph.IsMatching.exists_isMatching_of_deleteIncidenceSet`).
* The matching number `SimpleGraph.matchingNum G : ℕ∞` is the supremum of `M.edgeSet.encard` over
  all matchings `M : G.Subgraph`. Every simple graph with finite matching number admits a matching
  attaining `G.matchingNum` (`SimpleGraph.matchingNum_exists`). Every matching extends to a maximal
  matching (`SimpleGraph.Subgraph.IsMatching.exists_le_maximal`), and every simple graph satisfies
  `G.matchingNum ≤ G.vertexCoverNum` and `G.vertexCoverNum ≤ 2 * G.matchingNum`.
  If the vertex type `V` is finite, equality in `2 * G.matchingNum ≤ ENat.card V` holds exactly
  when `G` has a perfect matching. Infinitely many disjoint edges together with one isolated
  vertex give equality at `⊤` without a perfect matching.
* A subgraph `M` is a *maximum matching* (`SimpleGraph.Subgraph.IsMaximumMatching M`) if it is a
  matching whose edge set has `encard` at least that of every matching of `G`. A matching is maximum
  if and only if its edge-set `encard` equals `G.matchingNum`, every perfect matching is maximum,
  and every graph with finite matching number admits a maximum matching.
* **Optimality certificates**: whenever `M.edgeSet.encard = c.encard` in `ℕ∞` for a matching `M`
  and a vertex cover `c`, `M` is a maximum matching
  (`SimpleGraph.Subgraph.IsMatching.isMaximumMatching_of_encard_edgeSet_eq`) and `c` is a minimum
  vertex cover (`SimpleGraph.IsVertexCover.isMinimumVertexCover_of_encard_eq`), with `Set.ncard`
  forms for finite covers (`c.Finite`).

## Main definitions

* `SimpleGraph.matchingNum`: the supremum of `M.edgeSet.encard` over matchings `M` of `G`.
* `SimpleGraph.Subgraph.IsMaximumMatching M`: `M` is a matching maximizing `M.edgeSet.encard`.

## Main results

* `SimpleGraph.Subgraph.maximal_isMatching_iff`: a matching is maximal precisely when its vertex
  set is a vertex cover of `G`.
* `SimpleGraph.Subgraph.exists_isMatching_edgeSet_eq`: a set of pairwise disjoint edges of `G` is
  the edge set of a matching.
* `SimpleGraph.Subgraph.IsMatching.induce`: a subset of matched vertices closed under matching
  edges inherits a matching.
* `SimpleGraph.Subgraph.IsMatching.encard_edgeSet_le_encard_of_isVertexCover`: weak duality between
  matchings and vertex covers.
* `SimpleGraph.Subgraph.IsMatching.encard_verts_inter_left`,
  `SimpleGraph.Subgraph.IsMatching.verts_superset_iff_encard_edgeSet_eq`: matched-side edge
  counting and saturation in bipartite graphs.
* `SimpleGraph.matchingNum_exists`: existence of attaining matchings when `G.matchingNum ≠ ⊤`.
* `SimpleGraph.exists_maximal_isMatching`: existence of maximal matchings without finiteness.
* `SimpleGraph.matchingNum_le_vertexCoverNum` and
  `SimpleGraph.vertexCoverNum_le_two_mul_matchingNum`: general two-sided bounds between the
  matching number and the vertex cover number.
* `SimpleGraph.exists_isMatching_verts_eq_range_union_range`,
  `SimpleGraph.enatCard_le_matchingNum`: an indexed family of pairwise disjoint edges is a matching
  and bounds the matching number from below;
  `SimpleGraph.matchingNum_le_natCard_div_two`: on `n` vertices the matching number is at most
  `⌊n / 2⌋`.
* `SimpleGraph.two_mul_matchingNum_eq_card_iff`: a finite graph has a perfect matching if and
  only if twice its matching number equals its number of vertices.
* `SimpleGraph.Subgraph.isMaximumMatching_iff_encard_edgeSet_eq`: a matching is maximum if and only
  if its edge-set `encard` equals `G.matchingNum`.
* `SimpleGraph.exists_isMaximumMatching`: every simple graph with finite matching number admits a
  maximum matching.
* `SimpleGraph.Subgraph.IsMaximumMatching.maximal`: every finite maximum matching is maximal.
* `SimpleGraph.Subgraph.IsMaximumMatching.comap`: pull back a maximum matching along an
  embedding whose range is closed under matching edges and excludes finitely many matched
  vertices. Use `SimpleGraph.Embedding.induce` to restrict to an induced graph.
* `SimpleGraph.Subgraph.IsPerfectMatching.isMaximumMatching`: every perfect matching is maximum.
* `SimpleGraph.Iso.isMaximumMatching_map`: graph isomorphisms preserve maximum matchings.
* `SimpleGraph.matchingNum_sum`, `SimpleGraph.isMaximumMatching_subgraphSumEquiv_symm_iff`: the
  matching number is additive on disjoint sums `G ⊕g H`, and when it is finite the maximum matchings
  of `G ⊕g H` are the pairs of maximum matchings of `G` and `H`.
* `SimpleGraph.Subgraph.isMaximumMatching_iff_ncard_edgeSet_le`: when `G.matchingNum ≠ ⊤`,
  being maximum is equivalently characterized by `Set.ncard`.
* `SimpleGraph.Subgraph.IsMatching.isMaximumMatching_of_encard_edgeSet_eq`,
  `SimpleGraph.IsVertexCover.isMinimumVertexCover_of_encard_eq`: matching-cover optimality
  certificates in `ℕ∞` (and `Set.ncard` forms for finite covers), together with extremal witness
  and dual-witness characterizations whenever `G.matchingNum = G.vertexCoverNum`.

## References

* [Mathlib PR #33032](https://github.com/leanprover-community/mathlib4/pull/33032) for the design
  precedent of `SimpleGraph.Subgraph.IsMaximumMatching` and the matching-cover optimality
  certificates (while `SimpleGraph.matchingNum` and its basic API precede that interface).
-/

public section

open Function Set

namespace SimpleGraph

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-- A graph that alternates with respect to another graph has at most two neighbours at each
vertex: a third neighbour `c` of `v` equals one of two distinct neighbours `a` and `b`. -/
theorem IsAlternating.eq_or_eq_of_adj {K : SimpleGraph V} {v a b c : V}
    (h : K.IsAlternating G') (hab : a ≠ b) (ha : K.Adj v a) (hb : K.Adj v b) (hc : K.Adj v c) :
    c = a ∨ c = b := by
  by_contra! hne
  have := h hab ha hb
  have := h (Ne.symm hne.1) ha hc
  have := h (Ne.symm hne.2) hb hc
  tauto

/-- If a subgraph `N` alternates with respect to a subgraph `M`, then of two distinct edges of `N`
at a vertex, exactly one lies in `M`. -/
theorem IsAlternating.subgraph_adj_iff_not_adj {M N : G.Subgraph} {v a b : V}
    (h : N.spanningCoe.IsAlternating M.spanningCoe) (hab : a ≠ b) (ha : N.Adj v a)
    (hb : N.Adj v b) : M.Adj v a ↔ ¬M.Adj v b := by
  simpa only [Subgraph.spanningCoe_adj] using h hab ha hb

namespace Subgraph

variable {M M' : G.Subgraph}

/-- The empty subgraph is a matching. -/
@[simp]
theorem isMatching_bot : (⊥ : G.Subgraph).IsMatching := by
  intro v hv
  simp at hv

/-- The only matching of the empty graph is the empty subgraph. -/
@[simp]
theorem isMatching_of_bot_iff {M : (⊥ : SimpleGraph V).Subgraph} : M.IsMatching ↔ M = ⊥ := by
  refine ⟨fun hM ↦ ?_, fun h ↦ h ▸ isMatching_bot⟩
  rw [M.eq_bot_iff_verts_eq_empty]
  exact Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    obtain ⟨w, hvw, -⟩ := hM hv
    exact (SimpleGraph.bot_adj v w).mp (M.adj_sub hvw)

/-- Adding an edge disjoint from the vertices of a matching gives a matching. -/
theorem IsMatching.sup_subgraphOfAdj {M : G.Subgraph} {u v : V} (hM : M.IsMatching)
    (huv : G.Adj u v) (havoid : M.verts ⊆ ({u, v} : Set V)ᶜ) :
    (M ⊔ G.subgraphOfAdj huv).IsMatching := by
  refine hM.sup (.subgraphOfAdj huv) ?_
  rw [hM.support_eq_verts, (IsMatching.subgraphOfAdj huv).support_eq_verts,
    subgraphOfAdj_verts, Set.disjoint_left]
  exact fun _ hx hy ↦ havoid hx hy

/-- A set of pairwise disjoint edges of `G` is the edge set of a matching of `G`. -/
theorem exists_isMatching_edgeSet_eq [DecidableEq V] {t : Set (Sym2 V)} (ht : t ⊆ G.edgeSet)
    (hdisj : t.PairwiseDisjoint Sym2.toFinset) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet = t := by
  refine ⟨G.matchingSubgraph (Subtype.val ⁻¹' t), (G.matchingSubgraph_isMatching_iff _).2 <|
    Graph.isMatching_def.2
      ⟨fun e _ x ↦ (Graph.ofSimpleGraph G).not_isLoopAt e x, fun e he f hf hef x hx ↦ ?_⟩, ?_⟩
  · exact Finset.disjoint_left.1 (hdisj he hf fun h ↦ hef (Subtype.ext h))
      (Sym2.mem_toFinset.2 ((Graph.inc_ofSimpleGraph G).1 hx.1).2)
      (Sym2.mem_toFinset.2 ((Graph.inc_ofSimpleGraph G).1 hx.2).2)
  · rw [edgeSet_matchingSubgraph, Subtype.image_preimage_coe]
    exact Set.inter_eq_right.2 ht

/-- A subgraph `M` is a maximal matching if and only if it is a matching and its vertex set is a
vertex cover of `G`. -/
theorem maximal_isMatching_iff :
    Maximal IsMatching M ↔ M.IsMatching ∧ G.IsVertexCover M.verts := by
  refine ⟨fun ⟨hM, hmax⟩ ↦ ⟨hM, fun u v huv ↦ ?_⟩, fun ⟨hM, hcov⟩ ↦ ⟨hM, fun M' hM' hle ↦ ?_⟩⟩
  · by_contra! h
    have hsup := hM.sup_subgraphOfAdj huv (fun x hx hx' ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl <;> simp_all)
    have hback : M ⊔ G.subgraphOfAdj huv ≤ M := hmax hsup le_sup_left
    exact h.1 <| hback.1 <| mem_union_right _ (by simp [subgraphOfAdj_verts])
  · have hadj {x y : V} (hxy : M'.Adj x y) : M.Adj x y := by
      rcases hcov (M'.adj_sub hxy) with hx | hy
      · obtain ⟨w, hxw, -⟩ := hM hx
        exact hM'.eq_of_adj_left hxy (hle.2 hxw) ▸ hxw
      · obtain ⟨w, hyw, -⟩ := hM hy
        exact (hM'.eq_of_adj_left hxy.symm (hle.2 hyw) ▸ hyw).symm
    refine ⟨fun x hx ↦ ?_, fun _ _ hxy ↦ hadj hxy⟩
    obtain ⟨y, hxy, -⟩ := hM' hx
    exact (hadj hxy).fst_mem

/-- Build a bijection `M.edgeSet × Bool ≃ M.verts` by reading the two ordered endpoints `Sym2.out`
of each matching edge. Kept `private` because its values depend on `Sym2.out`'s choice. -/
private noncomputable def vertsEquivEdgeSetProdBool (hM : M.IsMatching) :
    M.edgeSet × Bool ≃ M.verts := by
  have hout (e : M.edgeSet) : M.Adj e.val.out.1 e.val.out.2 := by
    have he := e.property
    rwa [← Sym2.mk_fst_out_snd_out e.val, Subgraph.mem_edgeSet] at he
  refine Equiv.ofBijective
    (fun eb ↦ cond eb.2 ⟨eb.1.val.out.2, (hout eb.1).snd_mem⟩ ⟨eb.1.val.out.1, (hout eb.1).fst_mem⟩)
    ⟨fun ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have hto (e : M.edgeSet) (b : Bool) :
        hM.toEdge (cond b ⟨e.val.out.2, (hout e).snd_mem⟩ ⟨e.val.out.1, (hout e).fst_mem⟩) = e := by
      have he : hM.toEdge ⟨_, (hout e).fst_mem⟩ = e := Subtype.ext <|
        (congrArg Subtype.val (hM.toEdge_eq_of_adj (hout e))).trans (Sym2.mk_fst_out_snd_out e.val)
      cases b
      · exact he
      · exact (hM.toEdge_eq_toEdge_of_adj (hout e)).symm.trans he
    have heq : e₁ = e₂ := (hto e₁ b₁).symm.trans ((congrArg hM.toEdge h).trans (hto e₂ b₂))
    subst heq
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd (congrArg Subtype.val h) (M.adj_sub (hout e₁)).ne
    · exact absurd (congrArg Subtype.val h) (M.adj_sub (hout e₁)).ne.symm
    · rfl
  · let e : M.edgeSet := hM.toEdge ⟨v, hv⟩
    have hmem : v ∈ (e : Sym2 V) := hM.mem_coe_toEdge hv
    rw [← Sym2.mk_fst_out_snd_out e.val, Sym2.mem_iff] at hmem
    rcases hmem with hv₁ | hv₂
    · exact ⟨(e, false), Subtype.ext hv₁.symm⟩
    · exact ⟨(e, true), Subtype.ext hv₂.symm⟩

/-- The vertex set of a matching has extended cardinality twice that of its edge set. -/
theorem IsMatching.encard_verts (hM : M.IsMatching) :
    M.verts.encard = 2 * M.edgeSet.encard := by
  have hb : ENat.card Bool = 2 := by simp [ENat.card_eq_coe_fintype_card]
  calc
    M.verts.encard = ENat.card M.verts := ENat.card_coe_set_eq M.verts |>.symm
    _ = ENat.card (M.edgeSet × Bool) := (ENat.card_congr (vertsEquivEdgeSetProdBool hM)).symm
    _ = ENat.card M.edgeSet * ENat.card Bool := ENat.card_prod _ _
    _ = 2 * M.edgeSet.encard := by rw [hb, ENat.card_coe_set_eq, mul_comm]

/-- Comparing the extended vertex counts of two matchings is equivalent to comparing their
extended edge counts. The matchings may be in different graphs. -/
theorem IsMatching.encard_verts_le_iff {N : H.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching) :
    M.verts.encard ≤ N.verts.encard ↔ M.edgeSet.encard ≤ N.edgeSet.encard := by
  rw [hM.encard_verts, hN.encard_verts, ENat.mul_le_mul_left_iff (by decide) (by decide)]

/-- The vertex set of a matching has natural cardinality twice that of its edge set; when infinite,
both sides are zero. -/
theorem IsMatching.ncard_verts (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (vertsEquivEdgeSetProdBool hM), Nat.card_prod]
  have hb : Nat.card Bool = 2 := by simp
  rw [hb, mul_comm]

/-- The preimage of a matching of `H` along an embedding `f : G ↪g H` is a matching of `G`,
provided every `M`-neighbour of a vertex `f v` lies in the range of `f`. -/
protected theorem IsMatching.comap (f : G ↪g H) {M : H.Subgraph} (hM : M.IsMatching)
    (hf : ∀ v w, M.Adj (f v) w → w ∈ Set.range f) : (M.comap f.toHom).IsMatching := by
  intro v hv
  obtain ⟨w, hw, hu⟩ := hM hv
  obtain ⟨u, rfl⟩ := hf v w hw
  exact ⟨u, ⟨f.map_adj_iff.1 (M.adj_sub hw), hw⟩, fun u' hu' ↦ f.injective (hu _ hu'.2)⟩

/-- Inducing a matching on a subset of its vertices closed under matching edges gives a matching.
This generalizes Mathlib's `SimpleGraph.Subgraph.IsMatching.induce_connectedComponent`
(revision `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`) by using closure under the matching
adjacency in place of membership in an ambient connected component. -/
theorem IsMatching.induce (hM : M.IsMatching) {s : Set V} (hs : s ⊆ M.verts)
    (hclosed : ∀ ⦃u v⦄, u ∈ s → M.Adj u v → v ∈ s) : (M.induce s).IsMatching := by
  let f := Embedding.induce (G := G) s
  have hrestricted := hM.comap f (fun u v huv ↦ by
    simp only [f, Embedding.range_induce]
    exact hclosed u.property (by simpa only [f, Embedding.coe_induce] using huv))
  simpa only [f, map_comap_eq_induce, Embedding.range_induce, Set.inter_eq_right.mpr hs] using
    hrestricted.map f.toHom f.injective

/-- A set of vertices of a matching `M` that contains the `M`-partner of each of its vertices has
even `Set.ncard`: it is the vertex set of the matching `M.induce T`. When `T` is infinite its
`Set.ncard` is zero. -/
theorem IsMatching.even_ncard_of_forall_adj_mem (hM : M.IsMatching) {T : Set V}
    (hT : T ⊆ M.verts) (hcl : ∀ ⦃a b⦄, a ∈ T → M.Adj a b → b ∈ T) : Even T.ncard := by
  have h := (hM.induce hT hcl).ncard_verts
  rw [induce_verts] at h
  exact ⟨_, h.trans (two_mul _)⟩

/-- Twice `Set.encard` of the edge set of a matching is at most `ENat.card V`. -/
theorem IsMatching.two_mul_encard_edgeSet_le_card (hM : M.IsMatching) :
    2 * M.edgeSet.encard ≤ ENat.card V := by
  rw [← hM.encard_verts]
  exact M.verts.encard_le_card

/-- On a finite vertex type, twice the `ncard` of the edge set of a matching is at most
`Nat.card V`. -/
theorem IsMatching.two_mul_ncard_edgeSet_le_card [Finite V] (hM : M.IsMatching) :
    2 * M.edgeSet.ncard ≤ Nat.card V := by
  rw [← hM.ncard_verts]
  exact M.verts.ncard_le_card

/-- A matching has finitely many edges if and only if it has finitely many vertices. -/
@[simp]
theorem IsMatching.finite_edgeSet_iff (hM : M.IsMatching) : M.edgeSet.Finite ↔ M.verts.Finite := by
  have hsup : M.spanningCoe.support = M.verts := by
    ext v
    simp only [SimpleGraph.mem_support, Subgraph.spanningCoe_adj, ← Subgraph.mem_support,
      hM.support_eq_verts]
  rw [← hsup, ← Subgraph.edgeSet_spanningCoe M]
  exact M.spanningCoe.finite_edgeSet_iff_finite_support

/-- Twice `Set.encard` of the edge set of a perfect matching equals `ENat.card V`. -/
theorem IsPerfectMatching.two_mul_encard_edgeSet (hM : M.IsPerfectMatching) :
    2 * M.edgeSet.encard = ENat.card V := by
  rw [← hM.1.encard_verts, hM.2.verts_eq_univ, Set.encard_univ]

/-- Twice the `ncard` of the edge set of a perfect matching equals `Nat.card V`. -/
theorem IsPerfectMatching.two_mul_ncard_edgeSet (hM : M.IsPerfectMatching) :
    2 * M.edgeSet.ncard = Nat.card V := by
  have h := congrArg ENat.toNat hM.two_mul_encard_edgeSet
  simpa [Set.ncard_def, ENat.toNat_mul] using h

/-- **Weak duality.** Every matching has at most as many edges as the vertices in any vertex cover,
without finiteness assumptions. -/
theorem IsMatching.encard_edgeSet_le_encard_of_isVertexCover {C : Set V}
    (hM : M.IsMatching) (hC : G.IsVertexCover C) :
    M.edgeSet.encard ≤ C.encard := by
  classical
  have hout (e : M.edgeSet) : M.Adj e.val.out.1 e.val.out.2 := by
    have he := e.property
    rwa [← Sym2.mk_fst_out_snd_out e.val, Subgraph.mem_edgeSet] at he
  -- Send each matching edge to whichever of its `Sym2.out` endpoints lies in the cover `C`.
  let pick (e : Sym2 V) : V := if e.out.1 ∈ C then e.out.1 else e.out.2
  have hmaps : MapsTo pick M.edgeSet C := by
    intro e he
    have hadj : G.Adj e.out.1 e.out.2 := M.adj_sub (hout ⟨e, he⟩)
    dsimp [pick]
    split_ifs with h₁
    · exact h₁
    · exact (hC hadj).resolve_left h₁
  refine encard_le_encard_of_injOn hmaps fun e₁ he₁ e₂ he₂ heq ↦ ?_
  have hmem (e : Sym2 V) (he : e ∈ M.edgeSet) : pick e ∈ M.verts := by
    dsimp [pick]
    split_ifs <;> [exact (hout ⟨e, he⟩).fst_mem; exact (hout ⟨e, he⟩).snd_mem]
  have hto (e : Sym2 V) (he : e ∈ M.edgeSet) : hM.toEdge ⟨pick e, hmem e he⟩ = ⟨e, he⟩ := by
    ext1
    have hfst : (hM.toEdge ⟨e.out.1, (hout ⟨e, he⟩).fst_mem⟩ : Sym2 V) = e :=
      (congrArg Subtype.val (hM.toEdge_eq_of_adj (hout ⟨e, he⟩))).trans (Sym2.mk_fst_out_snd_out e)
    by_cases h₁ : e.out.1 ∈ C
    · have hp : (⟨pick e, hmem e he⟩ : M.verts) = ⟨e.out.1, (hout ⟨e, he⟩).fst_mem⟩ := by
        ext1; simp [pick, h₁]
      rw [hp, hfst]
    · have hp : (⟨pick e, hmem e he⟩ : M.verts) = ⟨e.out.2, (hout ⟨e, he⟩).snd_mem⟩ := by
        ext1; simp [pick, h₁]
      rw [hp, ← hM.toEdge_eq_toEdge_of_adj (hout ⟨e, he⟩), hfst]
  have hv : (⟨pick e₁, hmem e₁ he₁⟩ : M.verts) = ⟨pick e₂, hmem e₂ he₂⟩ := Subtype.ext heq
  exact congrArg Subtype.val ((hto e₁ he₁).symm.trans ((congrArg hM.toEdge hv).trans (hto e₂ he₂)))

/-- Every matching in a graph with a finite vertex cover has finitely many edges. -/
theorem IsMatching.finite_edgeSet_of_isVertexCover {C : Set V}
    (hM : M.IsMatching) (hC : G.IsVertexCover C) (hCfin : C.Finite) :
    M.edgeSet.Finite :=
  hCfin.finite_of_encard_le (hM.encard_edgeSet_le_encard_of_isVertexCover hC)

/-- **Weak duality in `ℕ`.** Every matching has at most as many edges as any finite vertex cover. -/
theorem IsMatching.ncard_edgeSet_le_ncard_of_isVertexCover {C : Set V}
    (hM : M.IsMatching) (hC : G.IsVertexCover C) (hCfin : C.Finite) :
    M.edgeSet.ncard ≤ C.ncard := by
  have hle := hM.encard_edgeSet_le_encard_of_isVertexCover hC
  rwa [← (hM.finite_edgeSet_of_isVertexCover hC hCfin).cast_ncard_eq, ← hCfin.cast_ncard_eq,
    Nat.cast_le] at hle

/-- Every matching covering `S` maps `S` injectively into the neighbourhood of `S` in `G`, so
`S.encard ≤ (⋃ x ∈ S, G.neighborSet x).encard`. -/
theorem IsMatching.encard_le_encard_biUnion_neighborSet {S : Set V}
    (hM : M.IsMatching) (hS : S ⊆ M.verts) :
    S.encard ≤ (⋃ x ∈ S, G.neighborSet x).encard := by
  choose f hf _ using fun x : S ↦ hM (hS x.property)
  rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  refine ENat.card_le_card_of_injective
    (f := fun x : S ↦ ⟨f x, mem_biUnion x.property (M.adj_sub (hf x))⟩) fun x₁ x₂ heq ↦ Subtype.ext
        ?_
  exact hM.eq_of_adj_left (hf x₁).symm (Subtype.mk.inj heq ▸ (hf x₂).symm)

/-- Every matching covering `S` maps `S` injectively into any finite neighbourhood of `S` in `G`, so
`S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard`. -/
theorem IsMatching.ncard_le_ncard_biUnion_neighborSet {S : Set V}
    (hM : M.IsMatching) (hS : S ⊆ M.verts) (hN : (⋃ x ∈ S, G.neighborSet x).Finite) :
    S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard := by
  have hle := hM.encard_le_encard_biUnion_neighborSet hS
  have hSfin : S.Finite := encard_lt_top_iff.1 (hle.trans_lt hN.encard_lt_top)
  rwa [← hSfin.cast_ncard_eq, ← hN.cast_ncard_eq, Nat.cast_le] at hle

/-- In a bipartite graph with sides `L` and `R`, sending each matched vertex in `L` to its incident
matching edge is a bijection `(M.verts ∩ L : Set V) ≃ M.edgeSet`. -/
private noncomputable def vertsInterLeftEquivEdgeSet {L R : Set V}
    (hM : M.IsMatching) (hLR : G.IsBipartiteWith L R) :
    ↑(M.verts ∩ L) ≃ M.edgeSet := by
  refine Equiv.ofBijective (fun x ↦ hM.toEdge ⟨x.val, x.property.1⟩) ⟨fun x₁ x₂ hx ↦ ?_, fun e ↦ ?_⟩
  · have hm₂ : x₂.val ∈ (hM.toEdge ⟨x₁.val, x₁.property.1⟩ : Sym2 V) := by
      simpa [← hx] using hM.mem_coe_toEdge x₂.property.1
    obtain ⟨w, hw, -⟩ := hM x₁.property.1
    have heq : (hM.toEdge ⟨x₁.val, x₁.property.1⟩ : Sym2 V) = s(x₁.val, w) :=
      congrArg Subtype.val (hM.toEdge_eq_of_adj hw)
    rw [heq, Sym2.mem_iff] at hm₂
    rcases hm₂ with h₁₂ | h₂w
    · exact Subtype.ext h₁₂.symm
    · subst h₂w
      exact False.elim <| hLR.disjoint.ne_of_mem x₂.property.2
        (hLR.mem_of_mem_adj x₁.property.2 (M.adj_sub hw)) rfl
  · have hout : M.Adj e.val.out.1 e.val.out.2 := by
      have he := e.property
      rwa [← Sym2.mk_fst_out_snd_out e.val, Subgraph.mem_edgeSet] at he
    have hfst : hM.toEdge ⟨e.val.out.1, hout.fst_mem⟩ = e :=
      Subtype.ext <| (congrArg Subtype.val (hM.toEdge_eq_of_adj hout)).trans
        (Sym2.mk_fst_out_snd_out e.val)
    rcases hLR.mem_of_adj (M.adj_sub hout) with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact ⟨⟨e.val.out.1, hout.fst_mem, h₁⟩, hfst⟩
    · exact ⟨⟨e.val.out.2, hout.snd_mem, h₂⟩,
        (hM.toEdge_eq_toEdge_of_adj hout).symm.trans hfst⟩

/-- In a bipartite graph with sides `L` and `R`, the number of matched vertices in `L` equals the
number of edges of the matching in `ℕ∞`. -/
theorem IsMatching.encard_verts_inter_left {L R : Set V}
    (hM : M.IsMatching) (hLR : G.IsBipartiteWith L R) :
    (M.verts ∩ L).encard = M.edgeSet.encard :=
  ENat.card_congr (vertsInterLeftEquivEdgeSet hM hLR)

/-- In a bipartite graph with sides `L` and `R`, the number of matched vertices in `L` equals the
number of edges of the matching in `ℕ`. -/
theorem IsMatching.ncard_verts_inter_left {L R : Set V}
    (hM : M.IsMatching) (hLR : G.IsBipartiteWith L R) :
    (M.verts ∩ L).ncard = M.edgeSet.ncard := by
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr (vertsInterLeftEquivEdgeSet hM hLR)

/-- When the left side `L` is finite, a matching saturates `L` if and only if its edge set has
extended cardinality `L.encard`. -/
theorem IsMatching.verts_superset_iff_encard_edgeSet_eq {L R : Set V}
    (hM : M.IsMatching) (hLR : G.IsBipartiteWith L R) (hL : L.Finite) :
    L ⊆ M.verts ↔ M.edgeSet.encard = L.encard := by
  rw [← hM.encard_verts_inter_left hLR]
  exact ⟨fun h ↦ by rw [inter_eq_right.2 h], fun h ↦
    (hL.subset inter_subset_right).eq_of_subset_of_encard_le inter_subset_right h.ge ▸
      inter_subset_left⟩

/-- When the left side `L` is finite, a matching saturates `L` if and only if its edge set has
natural cardinality `L.ncard`. -/
theorem IsMatching.verts_superset_iff_ncard_edgeSet_eq {L R : Set V}
    (hM : M.IsMatching) (hLR : G.IsBipartiteWith L R) (hL : L.Finite) :
    L ⊆ M.verts ↔ M.edgeSet.ncard = L.ncard := by
  rw [← hM.ncard_verts_inter_left hLR]
  exact ⟨fun h ↦ by rw [inter_eq_right.2 h],
    fun h ↦ eq_of_subset_of_ncard_le inter_subset_right h.ge hL ▸ inter_subset_left⟩

variable {u v : V}

/-- Removing the endpoints of an edge of a matching leaves a matching. -/
theorem IsMatching.deleteVerts_of_adj {M : G.Subgraph} (hM : M.IsMatching)
    (huv : M.Adj u v) : (M.deleteVerts {u, v}).IsMatching := by
  intro x hx
  obtain ⟨y, hxy, hy⟩ := hM hx.1
  have hxu : x ≠ u := fun h ↦ hx.2 (by simp [h])
  have hxv : x ≠ v := fun h ↦ hx.2 (by simp [h])
  have hyu : y ≠ u := fun h ↦ hxv (hM.eq_of_adj_left (h ▸ hxy.symm) huv)
  have hyv : y ≠ v := fun h ↦ hxu (hM.eq_of_adj_left (h ▸ hxy.symm) huv.symm)
  refine ⟨y, ?_, fun z hz ↦ hy z (deleteVerts_adj.1 hz).2.2.2.2⟩
  exact deleteVerts_adj.2 ⟨hx.1, hx.2, hxy.snd_mem, by simpa using And.intro hyu hyv, hxy⟩

/-- An edge of a matching and the matching left after removing its endpoints recover the original
matching. -/
theorem IsMatching.deleteVerts_sup_subgraphOfAdj_eq_self {M : G.Subgraph} (hM : M.IsMatching)
    (huv : M.Adj u v) : M.deleteVerts {u, v} ⊔ G.subgraphOfAdj (M.adj_sub huv) = M := by
  ext x y
  · simp only [verts_sup, deleteVerts_verts, subgraphOfAdj_verts, Set.mem_union,
      Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hu := huv.fst_mem
    have hv := huv.snd_mem
    grind
  · simp only [sup_adj, deleteVerts_adj, subgraphOfAdj_adj, Sym2.eq_iff]
    constructor
    · rintro (⟨-, -, -, -, h⟩ | h)
      · exact h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
    · intro hxy
      by_cases hx : x ∈ ({u, v} : Set V)
      · right
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨rfl, hM.eq_of_adj_left huv hxy⟩
        · exact Or.inr ⟨hM.eq_of_adj_left huv.symm hxy, rfl⟩
      · left
        refine ⟨hxy.fst_mem, hx, hxy.snd_mem, ?_, hxy⟩
        intro hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact hx (by simp [hM.eq_of_adj_left huv hxy.symm])
        · exact hx (by simp [hM.eq_of_adj_left huv.symm hxy.symm])

open Classical in
/-- A weight attached to a matching splits into the case where a vertex is unmatched and the
cases indexed by its unique matching neighbour. -/
theorem IsMatching.eq_ite_add_sum {A : Type*} [AddCommMonoid A] {M : G.Subgraph}
    (hM : M.IsMatching) (u : V) [Fintype (G.neighborSet u)] (a : A) :
    a = (if u ∉ M.verts then a else 0) +
      ∑ w : G.neighborSet u, if M.Adj u w then a else 0 := by
  classical
  by_cases hu : u ∉ M.verts
  · simp only [hu, not_false_eq_true, ↓reduceIte]
    have hn (w : G.neighborSet u) : ¬M.Adj u w := fun h ↦ hu h.fst_mem
    simp [hn]
  · obtain ⟨w, huw, hw⟩ := hM (not_not.1 hu)
    let w' : G.neighborSet u := ⟨w, M.adj_sub huw⟩
    rw [ite_eq_right hu, zero_add, Finset.sum_eq_single w']
    · simp [w', huw]
    · intro b _ hb
      rw [ite_eq_right]
      exact fun h ↦ hb (Subtype.ext (hw b h))
    · simp

end Subgraph

/-- A graph on an odd number of vertices has no perfect matching. -/
theorem ncard_isPerfectMatching_eq_zero_of_odd (G : SimpleGraph V)
    (hn : Odd (Nat.card V)) : {M : G.Subgraph | M.IsPerfectMatching}.ncard = 0 := by
  rw [← Set.ncard_empty G.Subgraph]
  refine congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 fun M hM ↦ ?_)
  have := Subgraph.IsPerfectMatching.two_mul_ncard_edgeSet hM
  obtain ⟨m, hm⟩ := hn
  omega

/-- The subgraph of `G ⊕g H` assembled from subgraphs `A` of `G` and `B` of `H` is a matching if
and only if `A` and `B` are. -/
theorem isMatching_subgraphSumEquiv_symm_iff {A : G.Subgraph} {B : H.Subgraph} :
    ((G.subgraphSumEquiv H).symm (A, B)).IsMatching ↔ A.IsMatching ∧ B.IsMatching := by
  constructor
  · intro hM
    have h : (G.subgraphSumEquiv H ((G.subgraphSumEquiv H).symm (A, B))).1.IsMatching ∧
        (G.subgraphSumEquiv H ((G.subgraphSumEquiv H).symm (A, B))).2.IsMatching := by
      rw [subgraphSumEquiv_apply]
      refine ⟨hM.comap _ fun _ w hw ↦ ?_, hM.comap _ fun _ w hw ↦ ?_⟩
      · cases w with
        | inl b => exact ⟨b, rfl⟩
        | inr b => simpa using Subgraph.adj_sub _ hw
      · cases w with
        | inl b => simpa using Subgraph.adj_sub _ hw
        | inr b => exact ⟨b, rfl⟩
    rwa [Equiv.apply_symm_apply] at h
  · rintro ⟨hA, hB⟩
    have hA' := hA.map (Embedding.sumInl (H := H)).toHom Sum.inl_injective
    have hB' := hB.map (Embedding.sumInr (G := G)).toHom Sum.inr_injective
    rw [subgraphSumEquiv_symm_apply]
    refine hA'.sup hB' ?_
    rw [hA'.support_eq_verts, hB'.support_eq_verts, Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    exact Sum.inr_ne_inl h

/-- A subgraph of the induced graph `G.induce s` is a matching if and only if its image in `G`
is. -/
theorem isMatching_subgraphInduceEquiv_iff {s : Set V} {M : (G.induce s).Subgraph} :
    (G.subgraphInduceEquiv s M).val.IsMatching ↔ M.IsMatching := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · rw [← (G.subgraphInduceEquiv s).symm_apply_apply M, subgraphInduceEquiv_symm_apply]
    exact hM.comap _ fun _ w hw ↦ ⟨⟨w, (G.subgraphInduceEquiv s M).property
      ((G.subgraphInduceEquiv s M).val.edge_vert hw.symm)⟩, rfl⟩
  · rw [subgraphInduceEquiv_apply_coe]
    exact hM.map _ (Embedding.induce (G := G) s).injective

/-- For `G₁ ≤ G₂`, a subgraph of `G₁` is a matching if and only if the corresponding subgraph of
`G₂` is. -/
theorem isMatching_subgraphEquivOfLE_iff {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    {M : G₁.Subgraph} : (subgraphEquivOfLE h M).val.IsMatching ↔ M.IsMatching := by
  refine ⟨fun hM v hv ↦ ?_, fun hM ↦ hM.map_ofLE h⟩
  obtain ⟨w, hvw, hw⟩ := hM (v := v) (by simpa using hv)
  simp only [subgraphEquivOfLE_apply_coe, Subgraph.map_adj, Relation.map_apply, Hom.coe_ofLE,
    id_eq, exists_eq_right_right, exists_eq_right] at hvw hw
  exact ⟨w, hvw, fun u hu ↦ hw u (by simpa using hu)⟩

/-- For `G₁ ≤ G₂`, a matching of `G₁` is a matching of `G₂` with the same vertices and as many
edges. -/
theorem Subgraph.IsMatching.exists_isMatching_of_le {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    {N : G₁.Subgraph} (hN : N.IsMatching) :
    ∃ N' : G₂.Subgraph, N'.IsMatching ∧ N'.verts = N.verts ∧
      N'.edgeSet.encard = N.edgeSet.encard := by
  refine ⟨_, (isMatching_subgraphEquivOfLE_iff h).mpr hN, ?_, ?_⟩ <;> simp

/-- The vertex `a`, isolated in `G.deleteIncidenceSet a`, is missed by every matching of that
graph. -/
theorem Subgraph.IsMatching.notMem_verts_deleteIncidenceSet {a : V}
    {N : (G.deleteIncidenceSet a).Subgraph} (hN : N.IsMatching) : a ∉ N.verts := fun ha ↦ by
  obtain ⟨w, hw, -⟩ := hN ha
  exact (deleteIncidenceSet_adj.mp (N.adj_sub hw)).2.1 rfl

/-- A matching of `G.deleteIncidenceSet a` is a matching of `G` that misses `a`, with the same
vertices and as many edges. -/
theorem Subgraph.IsMatching.exists_isMatching_of_deleteIncidenceSet {a : V}
    {N : (G.deleteIncidenceSet a).Subgraph} (hN : N.IsMatching) :
    ∃ N' : G.Subgraph, N'.IsMatching ∧ a ∉ N'.verts ∧ N'.verts = N.verts ∧
      N'.edgeSet.encard = N.edgeSet.encard := by
  obtain ⟨N', hN', hN'v, hN'e⟩ := hN.exists_isMatching_of_le (G.deleteIncidenceSet_le a)
  exact ⟨N', hN', hN'v ▸ hN.notMem_verts_deleteIncidenceSet, hN'v, hN'e⟩

/-- A matching of `G` missing `a` is a matching of `G.deleteIncidenceSet a` with the same vertices
and as many edges. -/
theorem Subgraph.IsMatching.exists_isMatching_deleteIncidenceSet {a : V} {N : G.Subgraph}
    (hN : N.IsMatching) (ha : a ∉ N.verts) :
    ∃ N' : (G.deleteIncidenceSet a).Subgraph, N'.IsMatching ∧ N'.verts = N.verts ∧
      N'.edgeSet.encard = N.edgeSet.encard := by
  have hsub : N.edgeSet ⊆ (G.deleteIncidenceSet a).edgeSet := by
    rintro ⟨x, y⟩ hxy
    rw [Subgraph.mem_edgeSet] at hxy
    exact deleteIncidenceSet_adj.mpr ⟨N.adj_sub hxy, fun h ↦ ha (h ▸ hxy.fst_mem),
      fun h ↦ ha (h ▸ hxy.snd_mem)⟩
  obtain ⟨N', rfl⟩ : ∃ N', (subgraphEquivOfLE (G.deleteIncidenceSet_le a) N').val = N :=
    ⟨_, congrArg Subtype.val (Equiv.apply_symm_apply _ ⟨N, hsub⟩)⟩
  exact ⟨N', (isMatching_subgraphEquivOfLE_iff _).mp hN, by simp, by simp⟩

/-- The matchings of the disjoint sum `G ⊕g H` are the pairs of matchings of `G` and `H`, through
`SimpleGraph.subgraphSumEquiv`. -/
@[expose, simps apply_fst_coe apply_snd_coe symm_apply_coe]
def matchingSumEquiv (G : SimpleGraph V) (H : SimpleGraph W) :
    {M : (G ⊕g H).Subgraph // M.IsMatching} ≃
      {A : G.Subgraph // A.IsMatching} × {B : H.Subgraph // B.IsMatching} where
  toFun M :=
    (⟨(G.subgraphSumEquiv H M.val).1, (isMatching_subgraphSumEquiv_symm_iff.1
        (((G.subgraphSumEquiv H).symm_apply_apply M.val).symm ▸ M.property)).1⟩,
      ⟨(G.subgraphSumEquiv H M.val).2, (isMatching_subgraphSumEquiv_symm_iff.1
        (((G.subgraphSumEquiv H).symm_apply_apply M.val).symm ▸ M.property)).2⟩)
  invFun A := ⟨(G.subgraphSumEquiv H).symm (A.1.val, A.2.val),
    isMatching_subgraphSumEquiv_symm_iff.2 ⟨A.1.property, A.2.property⟩⟩
  left_inv M := Subtype.ext ((G.subgraphSumEquiv H).symm_apply_apply M.val)
  right_inv A := by ext1 <;> simp only [Equiv.apply_symm_apply]

/-- The matchings of the induced graph `G.induce s` are the matchings of `G` whose vertices lie in
`s`, through `SimpleGraph.subgraphInduceEquiv`. -/
@[expose, simps]
def matchingInduceEquiv (G : SimpleGraph V) (s : Set V) :
    {M : (G.induce s).Subgraph // M.IsMatching} ≃
      {M : {M : G.Subgraph // M.IsMatching} // M.val.verts ⊆ s} where
  toFun M := ⟨⟨G.subgraphInduceEquiv s M.val, isMatching_subgraphInduceEquiv_iff.2 M.property⟩,
    (G.subgraphInduceEquiv s M.val).property⟩
  invFun M := ⟨(G.subgraphInduceEquiv s).symm ⟨M.val.val, M.property⟩, by
    rw [← isMatching_subgraphInduceEquiv_iff, Equiv.apply_symm_apply]
    exact M.val.property⟩
  left_inv M := Subtype.ext ((G.subgraphInduceEquiv s).symm_apply_apply M.val)
  right_inv M := by simp only [Equiv.apply_symm_apply]

/-- Adjoining a fixed edge identifies matchings avoiding both endpoints with matchings containing
that edge. The inverse removes the endpoints. -/
def matchingContainingEdgeEquiv {u v : V} (huv : G.Adj u v) :
    {M : {M : G.Subgraph // M.IsMatching} // M.val.verts ⊆ ({u, v} : Set V)ᶜ} ≃
      {M : {M : G.Subgraph // M.IsMatching} // M.val.Adj u v} where
  toFun M := ⟨⟨M.val.val ⊔ G.subgraphOfAdj huv,
    M.val.property.sup_subgraphOfAdj huv M.property⟩,
    Subgraph.sup_adj.2 (.inr (subgraphOfAdj_adj_self huv))⟩
  invFun M := ⟨⟨M.val.val.deleteVerts {u, v},
    M.val.property.deleteVerts_of_adj M.property⟩, fun _ hx ↦ hx.2⟩
  left_inv M := by
    have hdisj : Disjoint M.val.val.verts (G.subgraphOfAdj huv).verts := by
      rw [subgraphOfAdj_verts, Set.disjoint_left]
      exact fun _ hx hy ↦ M.property hx hy
    exact Subtype.ext (Subtype.ext (by
      simpa only [subgraphOfAdj_verts] using Subgraph.deleteVerts_sup_eq_left hdisj))
  right_inv M := Subtype.ext (Subtype.ext
    (M.val.property.deleteVerts_sup_subgraphOfAdj_eq_self M.property))

/-- The forward direction adjoins the specified edge. -/
@[simp]
theorem matchingContainingEdgeEquiv_apply_coe_coe {u v : V} (huv : G.Adj u v)
    (M : {M : {M : G.Subgraph // M.IsMatching} // M.val.verts ⊆ ({u, v} : Set V)ᶜ}) :
    (matchingContainingEdgeEquiv huv M).val.val = M.val.val ⊔ G.subgraphOfAdj huv := (rfl)

/-- The inverse direction removes the endpoints of the specified edge. -/
@[simp]
theorem matchingContainingEdgeEquiv_symm_apply_coe_coe {u v : V} (huv : G.Adj u v)
    (M : {M : {M : G.Subgraph // M.IsMatching} // M.val.Adj u v}) :
    ((matchingContainingEdgeEquiv huv).symm M).val.val = M.val.val.deleteVerts {u, v} := (rfl)

/-- Every neighbour of a vertex outside a vertex cover `C` belongs to `C`. -/
theorem IsVertexCover.biUnion_neighborSet_sdiff_subset {C : Set V}
    (hC : G.IsVertexCover C) (L : Set V) :
    (⋃ x ∈ L \ C, G.neighborSet x) ⊆ C := by
  rintro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hy
  exact (hC hxy).resolve_left hx.2

section matchingNum

/-- The matching number of `G` is the supremum of the number of edges in a matching of `G`. -/
noncomputable def matchingNum (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (M : G.Subgraph) (_ : M.IsMatching), M.edgeSet.encard

/-- Unfolding lemma for `SimpleGraph.matchingNum`. -/
theorem matchingNum_def (G : SimpleGraph V) :
    G.matchingNum = ⨆ (M : G.Subgraph) (_ : M.IsMatching), M.edgeSet.encard :=
  (rfl)

/-- `G.matchingNum` is at most `n` if and only if every matching of `G` has at most `n` edges. -/
theorem matchingNum_le_iff {n : ℕ∞} :
    G.matchingNum ≤ n ↔ ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.encard ≤ n := by
  simp [matchingNum_def]

/-- `n ≤ G.matchingNum` if and only if `n` bounds every upper bound on the edge counts of matchings
of `G`. -/
theorem le_matchingNum_iff {n : ℕ∞} :
    n ≤ G.matchingNum ↔
      ∀ m : ℕ∞, (∀ M : G.Subgraph, M.IsMatching → M.edgeSet.encard ≤ m) → n ≤ m := by
  simp [matchingNum_def, le_iSup_iff]

/-- Every matching of `G` has extended edge cardinality at most `G.matchingNum`. -/
theorem Subgraph.IsMatching.encard_edgeSet_le_matchingNum {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.encard ≤ G.matchingNum :=
  matchingNum_le_iff.mp le_rfl M hM

/-- Every matching of `G` has natural edge cardinality at most `G.matchingNum`. -/
theorem Subgraph.IsMatching.ncard_edgeSet_le_matchingNum {M : G.Subgraph} (hM : M.IsMatching) :
    (M.edgeSet.ncard : ℕ∞) ≤ G.matchingNum := by
  obtain hfin | hinf := M.edgeSet.finite_or_infinite
  · rw [hfin.cast_ncard_eq]
    exact hM.encard_edgeSet_le_matchingNum
  · simp [hinf.ncard]

/-- The matching number of any simple graph is at most its vertex cover number. -/
theorem matchingNum_le_vertexCoverNum (G : SimpleGraph V) :
    G.matchingNum ≤ G.vertexCoverNum := by
  obtain ⟨C, hCnum, hC⟩ := G.vertexCoverNum_exists
  exact matchingNum_le_iff.2 fun M hM ↦ hCnum ▸ hM.encard_edgeSet_le_encard_of_isVertexCover hC

/-- Every simple graph with finite matching number has a matching attaining `G.matchingNum`. -/
theorem matchingNum_exists (hfin : G.matchingNum ≠ ⊤) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.encard = G.matchingNum := by
  have : Nonempty {M : G.Subgraph // M.IsMatching} := ⟨⟨⊥, Subgraph.isMatching_bot⟩⟩
  have hsup : (⨆ M : {M : G.Subgraph // M.IsMatching}, M.val.edgeSet.encard) = G.matchingNum := by
    rw [matchingNum_def, iSup_subtype]
  obtain ⟨M, hM⟩ := ENat.exists_eq_iSup_of_lt_top (hsup ▸ lt_top_iff_ne_top.2 hfin)
  exact ⟨M.val, M.property, hM.trans hsup⟩

/-- A matching attaining a finite matching number is maximal. -/
theorem Subgraph.IsMatching.maximal_of_encard_edgeSet_eq_matchingNum {M : G.Subgraph}
    (hM : M.IsMatching) (hfin : G.matchingNum ≠ ⊤) (heq : M.edgeSet.encard = G.matchingNum) :
    Maximal Subgraph.IsMatching M := by
  refine maximal_iff_forall_gt.mpr ⟨hM, fun M' hlt hM' ↦ ?_⟩
  have hssub : M.edgeSet ⊂ M'.edgeSet := Subgraph.IsMatching.strictMonoOn_edgeSet hM hM' hlt
  have hMfin : M.edgeSet.Finite := encard_ne_top_iff.1 (heq.trans_ne hfin)
  have hlt_encard : M.edgeSet.encard < M'.edgeSet.encard := hMfin.encard_lt_encard hssub
  exact (hlt_encard.trans_le (hM'.encard_edgeSet_le_matchingNum.trans_eq heq.symm)).false

/-- The supremum of a directed set of matchings is a matching. -/
theorem Subgraph.IsMatching.sSup_of_directedOn {s : Set G.Subgraph}
    (hs : ∀ M ∈ s, M.IsMatching) (hd : DirectedOn (· ≤ ·) s) :
    (sSup s).IsMatching := by
  intro v hv
  rw [Subgraph.verts_sSup] at hv
  obtain ⟨M, hM, hvM⟩ := Set.mem_iUnion₂.mp hv
  obtain ⟨w, hvw, -⟩ := hs M hM hvM
  refine ⟨w, Subgraph.sSup_adj.mpr ⟨M, hM, hvw⟩, ?_⟩
  intro u hvu
  obtain ⟨N, hN, hvuN⟩ := Subgraph.sSup_adj.mp hvu
  obtain ⟨P, hP, hMP, hNP⟩ := hd M hM N hN
  exact (hs P hP).eq_of_adj_left (hNP.2 hvuN) (hMP.2 hvw)

/-- Every matching extends to an inclusion-maximal matching, by Zorn's lemma. -/
theorem Subgraph.IsMatching.exists_le_maximal {M : G.Subgraph} (hM : M.IsMatching) :
    ∃ N : G.Subgraph, M ≤ N ∧ Maximal Subgraph.IsMatching N := by
  exact zorn_le_nonempty₀ {N : G.Subgraph | N.IsMatching}
    (fun c hcs hc _ _ ↦
      ⟨sSup c, Subgraph.IsMatching.sSup_of_directedOn (fun N hN ↦ hcs hN) hc.directedOn,
        fun _ hN ↦ le_sSup hN⟩) M hM

/-- Every simple graph has a maximal matching, even if its matching number is infinite. -/
theorem exists_maximal_isMatching (G : SimpleGraph V) :
    ∃ M : G.Subgraph, Maximal Subgraph.IsMatching M := by
  obtain ⟨M, -, hM⟩ := (Subgraph.isMatching_bot (G := G)).exists_le_maximal
  exact ⟨M, hM⟩

/-- The vertex cover number of any simple graph is at most twice its matching number. -/
theorem vertexCoverNum_le_two_mul_matchingNum (G : SimpleGraph V) :
    G.vertexCoverNum ≤ 2 * G.matchingNum := by
  obtain ⟨M, hMmax⟩ := G.exists_maximal_isMatching
  obtain ⟨hM, hcov⟩ := Subgraph.maximal_isMatching_iff.1 hMmax
  exact hcov.vertexCoverNum_le.trans <|
    hM.encard_verts.trans_le (mul_le_mul_right hM.encard_edgeSet_le_matchingNum 2)

/-- A matching whose edge count equals the size of some vertex cover attains `G.matchingNum`. -/
theorem Subgraph.IsMatching.encard_edgeSet_eq_matchingNum_of_isVertexCover
    {M : G.Subgraph} {C : Set V} (hM : M.IsMatching) (hC : G.IsVertexCover C)
    (heq : M.edgeSet.encard = C.encard) :
    M.edgeSet.encard = G.matchingNum :=
  le_antisymm hM.encard_edgeSet_le_matchingNum <|
    G.matchingNum_le_vertexCoverNum.trans (hC.vertexCoverNum_le.trans_eq heq.symm)

/-- A vertex cover whose size equals the edge count of some matching attains `G.vertexCoverNum`. -/
theorem IsVertexCover.encard_eq_vertexCoverNum_of_isMatching
    {C : Set V} {M : G.Subgraph} (hC : G.IsVertexCover C) (hM : M.IsMatching)
    (heq : M.edgeSet.encard = C.encard) :
    C.encard = G.vertexCoverNum :=
  le_antisymm (heq ▸ hM.encard_edgeSet_le_matchingNum.trans G.matchingNum_le_vertexCoverNum)
    hC.vertexCoverNum_le

/-- The empty graph has matching number zero. -/
@[simp]
theorem matchingNum_bot : (⊥ : SimpleGraph V).matchingNum = 0 :=
  nonpos_iff_eq_zero.1 <| (matchingNum_le_vertexCoverNum ⊥).trans_eq vertexCoverNum_bot

/-- A graph on at most one vertex has matching number zero. -/
@[simp]
theorem matchingNum_of_subsingleton [Subsingleton V] : G.matchingNum = 0 :=
  nonpos_iff_eq_zero.1 <| G.matchingNum_le_vertexCoverNum.trans_eq vertexCoverNum_of_subsingleton

/-- `G.matchingNum` vanishes if and only if `G` has no edges. -/
@[simp]
theorem matchingNum_eq_zero : G.matchingNum = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ matchingNum_bot⟩
  rw [eq_bot_iff_forall_not_adj]
  intro u v huv
  have hle := (Subgraph.IsMatching.subgraphOfAdj huv).encard_edgeSet_le_matchingNum
  rw [h, nonpos_iff_eq_zero, encard_eq_zero] at hle
  exact Set.notMem_empty s(u, v) (hle ▸ (G.subgraphOfAdj huv).mem_edgeSet.2 (by simp))

/-- A simple graph has matching number at least one if and only if it has at least one edge. -/
@[simp]
theorem one_le_matchingNum_iff : 1 ≤ G.matchingNum ↔ G ≠ ⊥ := by
  rw [Order.one_le_iff_ne_zero, ne_eq, matchingNum_eq_zero]

/-- A simple graph has infinite matching number if and only if it has infinite vertex cover
number. -/
theorem matchingNum_eq_top_iff_vertexCoverNum_eq_top :
    G.matchingNum = ⊤ ↔ G.vertexCoverNum = ⊤ := by
  refine ⟨fun h ↦ top_unique (h ▸ G.matchingNum_le_vertexCoverNum), fun h ↦ ?_⟩
  by_contra hne
  have h2ne : 2 * G.matchingNum ≠ ⊤ := by simp [two_mul, hne]
  exact h2ne (top_unique (h ▸ G.vertexCoverNum_le_two_mul_matchingNum))

/-- Twice the matching number of `G` is at most the cardinality of the vertex type. -/
theorem two_mul_matchingNum_le_card : 2 * G.matchingNum ≤ ENat.card V := by
  simp only [matchingNum_def, ENat.mul_iSup, iSup_le_iff]
  exact fun _ hM ↦ hM.two_mul_encard_edgeSet_le_card

/-- The matching number `G.matchingNum` (defined via `Set.encard`) is at most `ENat.card V`. -/
theorem matchingNum_le_card : G.matchingNum ≤ ENat.card V :=
  (le_mul_of_one_le_left zero_le one_le_two).trans two_mul_matchingNum_le_card

/-- Every graph on a finite vertex type has finite matching number. -/
@[simp]
theorem matchingNum_ne_top_of_finite [Finite V] : G.matchingNum ≠ ⊤ :=
  ne_top_of_le_ne_top vertexCoverNum_ne_top_of_finite G.matchingNum_le_vertexCoverNum

/-- The matching number of a graph on `n` vertices is at most `⌊n / 2⌋`. -/
theorem matchingNum_le_natCard_div_two [Finite V] : G.matchingNum ≤ (Nat.card V / 2 : ℕ) := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (G.matchingNum_ne_top_of_finite)
  have h := G.two_mul_matchingNum_le_card
  rw [← hk, ENat.card_eq_coe_natCard] at h
  rw [← hk, Nat.cast_le]
  norm_cast at h
  omega

/-- If `a i` and `b i` are adjacent for every `i : ι` and the vertices `a i`, `b i` are pairwise
distinct, then the edges `s(a i, b i)` form a matching: it covers exactly the vertices `a i` and
`b i`, and has one edge for each index. -/
theorem exists_isMatching_verts_eq_range_union_range {ι : Type*} {a b : ι → V}
    (hab : Injective (Sum.elim a b)) (hadj : ∀ i, G.Adj (a i) (b i)) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = range a ∪ range b ∧
      M.edgeSet.encard = ENat.card ι := by
  have ha : Injective a := hab.comp Sum.inl_injective
  have hb : Injective b := hab.comp Sum.inr_injective
  have hdisj : Disjoint (range a) (range b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr (hab (a₁ := .inl i) (a₂ := .inr j) hj.symm)
  let f : range a ≃ range b := (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective b hb)
  obtain ⟨M, hMverts, hM⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdisj f
    fun v ↦ by simpa [f, Equiv.apply_ofInjective_symm] using hadj ((Equiv.ofInjective a ha).symm v)
  have h : 2 * M.edgeSet.encard = 2 * ENat.card ι := by
    rw [← hM.encard_verts, hMverts, ← Sum.elim_range, hab.encard_range, ENat.card_sum, two_mul]
  exact ⟨M, hM, hMverts, (ENat.mul_right_strictMono (by simp) (by simp)).injective h⟩

/-- If `a i` and `b i` are adjacent for every `i : ι` and the vertices `a i`, `b i` are pairwise
distinct, then the edges `s(a i, b i)` form a matching, so `G.matchingNum` is at least the number
of indices. -/
theorem enatCard_le_matchingNum {ι : Type*} {a b : ι → V} (hab : Injective (Sum.elim a b))
    (hadj : ∀ i, G.Adj (a i) (b i)) : ENat.card ι ≤ G.matchingNum := by
  obtain ⟨M, hM, -, hMe⟩ := exists_isMatching_verts_eq_range_union_range hab hadj
  exact hMe ▸ hM.encard_edgeSet_le_matchingNum

/-- The matching number of `G` is at most the number of edges of `G`. -/
theorem matchingNum_le_encard_edgeSet : G.matchingNum ≤ G.edgeSet.encard :=
  matchingNum_le_iff.2 fun M _ ↦ encard_le_encard M.edgeSet_subset

/-- Every graph with finitely many edges has finite matching number. -/
@[simp]
theorem matchingNum_ne_top_of_finite_edgeSet (h : G.edgeSet.Finite) : G.matchingNum ≠ ⊤ :=
  ne_top_of_le_ne_top (encard_ne_top_iff.2 h) matchingNum_le_encard_edgeSet

/-- If the matching number is finite, then every matching has finitely many edges. -/
theorem Subgraph.IsMatching.finite_edgeSet_of_matchingNum_ne_top {M : G.Subgraph}
    (hM : M.IsMatching) (h : G.matchingNum ≠ ⊤) : M.edgeSet.Finite :=
  Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top h hM.encard_edgeSet_le_matchingNum)

/-- Subgraph containment is monotone for `SimpleGraph.matchingNum`. -/
theorem IsContained.matchingNum_le_matchingNum (h : G ⊑ H) :
    G.matchingNum ≤ H.matchingNum := by
  obtain ⟨f⟩ := h
  refine matchingNum_le_iff.2 fun M hM ↦ ?_
  exact (Subgraph.encard_edgeSet_map f.toHom M f.injective.injOn).symm.trans_le
    (hM.map f.toHom f.injective).encard_edgeSet_le_matchingNum

/-- Edge-order monotonicity for `SimpleGraph.matchingNum`. -/
@[gcongr]
theorem matchingNum_mono (h : G ≤ G') : G.matchingNum ≤ G'.matchingNum :=
  (IsContained.of_le h).matchingNum_le_matchingNum

/-- Isomorphic simple graphs have equal matching numbers. -/
theorem matchingNum_congr (f : G ≃g H) : G.matchingNum = H.matchingNum :=
  le_antisymm f.isContained.matchingNum_le_matchingNum
    f.symm.isContained.matchingNum_le_matchingNum

/-- Every perfect matching attains the matching number. -/
theorem Subgraph.IsPerfectMatching.encard_edgeSet_eq_matchingNum {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : M.edgeSet.encard = G.matchingNum :=
  le_antisymm hM.1.encard_edgeSet_le_matchingNum <|
    (ENat.mul_le_mul_left_iff (a := 2) (by simp) (by simp)).mp
      (hM.two_mul_encard_edgeSet ▸ G.two_mul_matchingNum_le_card)

/-- Twice the matching number of a finite graph equals its number of vertices if and only if
the graph has a perfect matching. -/
theorem two_mul_matchingNum_eq_card_iff [Finite V] (G : SimpleGraph V) :
    2 * G.matchingNum = ENat.card V ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  constructor
  · intro h
    obtain ⟨M, hM, hcard⟩ := G.matchingNum_exists matchingNum_ne_top_of_finite
    refine ⟨M, hM, Subgraph.isSpanning_iff.2 ?_⟩
    apply (toFinite M.verts).eq_of_subset_of_encard_le (subset_univ _)
    simpa only [encard_univ, hM.encard_verts, hcard] using h.ge
  · rintro ⟨M, hM⟩
    rw [← hM.encard_edgeSet_eq_matchingNum, hM.two_mul_encard_edgeSet]

end matchingNum

/-! ### Maximum matchings -/

namespace Subgraph

variable {M M' : G.Subgraph}

/-- A subgraph `M` of `G` is a *maximum matching* if it is a matching whose edge set has
extended cardinality `Set.encard` in `ℕ∞` at least that of every matching of `G` (every infinite
edge set counts as `⊤`). -/
def IsMaximumMatching (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ IsMaxOn (fun M : G.Subgraph ↦ M.edgeSet.encard) {M | M.IsMatching} M

theorem isMaximumMatching_def :
    M.IsMaximumMatching ↔
      M.IsMatching ∧ ∀ ⦃M' : G.Subgraph⦄, M'.IsMatching → M'.edgeSet.encard ≤ M.edgeSet.encard := by
  simp [IsMaximumMatching, isMaxOn_iff]

/-- Every maximum matching is a matching. -/
@[grind →]
theorem IsMaximumMatching.isMatching (hM : M.IsMaximumMatching) : M.IsMatching :=
  hM.1

/-- Every matching has edge-set `Set.encard` at most that of a maximum matching. -/
theorem IsMaximumMatching.le_encard_edgeSet (hM : M.IsMaximumMatching) (hM' : M'.IsMatching) :
    M'.edgeSet.encard ≤ M.edgeSet.encard :=
  (isMaximumMatching_def.mp hM).2 hM'

/-- The restriction `Subgraph.comap` of a maximum matching along a graph embedding is maximum
if no matching edge crosses the range and only finitely many matched vertices lie outside it. -/
protected theorem IsMaximumMatching.comap (f : G ↪g H) {M : H.Subgraph}
    (hM : M.IsMaximumMatching) (hclosed : ∀ v w, M.Adj (f v) w → w ∈ range f)
    (hfin : (M.verts \ range f).Finite) : (M.comap f.toHom).IsMaximumMatching := by
  have hL := hM.isMatching.comap f hclosed
  rw [isMaximumMatching_def]
  refine ⟨hL, fun P hP ↦ ?_⟩
  let R := M.induce (M.verts \ range f)
  have hR : R.IsMatching :=
    hM.isMatching.induce sdiff_subset fun _ _ hu huv ↦
      ⟨huv.snd_mem, fun ⟨x, hx⟩ ↦ hu.2 (hclosed x _ (hx ▸ huv.symm))⟩
  let P' := P.map f.toHom
  have hP' : P'.IsMatching := hP.map f.toHom f.injective
  have hRv : R.verts = M.verts \ range f := induce_verts _ _
  have hdisj : Disjoint R.verts P'.verts := by
    dsimp only [P']
    rw [hRv, map_verts, Embedding.coe_toHom]
    exact disjoint_of_subset_right (image_subset_range _ _) disjoint_sdiff_left
  -- Replace the part inside the range by P', keeping the matching outside.
  have hjoin := hR.sup hP' (by rwa [hR.support_eq_verts, hP'.support_eq_verts])
  have hle := (hjoin.encard_verts_le_iff hM.isMatching).2 (hM.le_encard_edgeSet hjoin)
  rw [verts_sup, encard_union_eq hdisj, hRv,
    ← M.verts.encard_sdiff_add_encard_inter (range f)] at hle
  have hverts := (ENat.add_le_add_iff_left hfin.encard_lt_top.ne).mp hle
  dsimp only [P'] at hverts
  rw [map_verts, Embedding.coe_toHom, ← image_preimage_eq_inter_range,
    f.injective.encard_image, f.injective.encard_image] at hverts
  apply (hP.encard_verts_le_iff hL).1
  simpa only [comap_verts, Embedding.coe_toHom] using hverts

/-- A matching is maximum if and only if its edge-set `Set.encard` equals the matching number. -/
theorem isMaximumMatching_iff_encard_edgeSet_eq :
    M.IsMaximumMatching ↔ M.IsMatching ∧ M.edgeSet.encard = G.matchingNum := by
  refine ⟨fun ⟨hM, hmax⟩ ↦ ⟨hM, ?_⟩, fun ⟨hM, h⟩ ↦
    isMaximumMatching_def.2 ⟨hM, fun _ hM' ↦ hM'.encard_edgeSet_le_matchingNum.trans_eq h.symm⟩⟩
  rw [matchingNum_def]
  exact (IsMaxOn.iSup_eq hM hmax).symm.trans iSup_subtype

/-- Every maximum matching has edge-set `Set.encard` equal to the matching number. -/
@[grind →]
theorem IsMaximumMatching.encard_edgeSet_eq (hM : M.IsMaximumMatching) :
    M.edgeSet.encard = G.matchingNum :=
  (isMaximumMatching_iff_encard_edgeSet_eq.mp hM).2

/-- A finite maximum matching is a maximal matching. -/
theorem IsMaximumMatching.maximal (hM : M.IsMaximumMatching) (hfin : M.edgeSet.Finite) :
    Maximal Subgraph.IsMatching M :=
  hM.isMatching.maximal_of_encard_edgeSet_eq_matchingNum
    (hM.encard_edgeSet_eq ▸ hfin.encard_lt_top.ne) hM.encard_edgeSet_eq

/-- The edge-set `Set.encard` of a maximum matching is the greatest `Set.encard` among all
matchings. -/
theorem IsMaximumMatching.isGreatest_encard_edgeSet (hM : M.IsMaximumMatching) :
    IsGreatest {n : ℕ∞ | ∃ M' : G.Subgraph, M'.IsMatching ∧ M'.edgeSet.encard = n}
      M.edgeSet.encard :=
  ⟨⟨M, hM.isMatching, rfl⟩, fun _ ⟨_, hM', hM'n⟩ ↦ hM'n ▸ hM.le_encard_edgeSet hM'⟩

/-- Every perfect matching is a maximum matching. -/
theorem IsPerfectMatching.isMaximumMatching (hM : M.IsPerfectMatching) : M.IsMaximumMatching :=
  isMaximumMatching_iff_encard_edgeSet_eq.mpr ⟨hM.1, hM.encard_edgeSet_eq_matchingNum⟩

/-- The empty subgraph is a maximum matching if and only if the graph has no edges. -/
@[simp]
theorem isMaximumMatching_bot_iff : (⊥ : G.Subgraph).IsMaximumMatching ↔ G = ⊥ := by
  rw [isMaximumMatching_iff_encard_edgeSet_eq, edgeSet_bot, Set.encard_empty,
    eq_comm (a := (0 : ℕ∞)), matchingNum_eq_zero]
  simp

/-- The unique maximum matching of the empty graph is the empty subgraph. -/
@[simp]
theorem isMaximumMatching_of_bot_iff {M : (⊥ : SimpleGraph V).Subgraph} :
    M.IsMaximumMatching ↔ M = ⊥ := by
  rw [isMaximumMatching_iff_encard_edgeSet_eq, isMatching_of_bot_iff, matchingNum_bot]
  exact and_iff_left_of_imp fun h ↦ by rw [h, edgeSet_bot, Set.encard_empty]

/-- On a subsingleton vertex type, the unique maximum matching is the empty subgraph. -/
@[simp]
theorem isMaximumMatching_of_subsingleton_iff [Subsingleton V] :
    M.IsMaximumMatching ↔ M = ⊥ := by
  have hG : G = ⊥ := Subsingleton.elim G ⊥
  subst hG
  exact isMaximumMatching_of_bot_iff

/-- A finite maximum matching has edge-set `ncard` at least that of every matching. -/
theorem IsMaximumMatching.le_ncard_edgeSet (hM : M.IsMaximumMatching) (hM' : M'.IsMatching)
    (hfin : M.edgeSet.Finite) : M'.edgeSet.ncard ≤ M.edgeSet.ncard := by
  have hle := hM.le_encard_edgeSet hM'
  exact (Set.encard_le_encard_iff_ncard_le_ncard (hfin.finite_of_encard_le hle) hfin).1 hle

/-- Every maximum matching has edge-set `ncard` equal to `G.matchingNum.toNat`. -/
theorem IsMaximumMatching.ncard_edgeSet_eq_toNat (hM : M.IsMaximumMatching) :
    M.edgeSet.ncard = G.matchingNum.toNat := by
  rw [Set.ncard_def, hM.encard_edgeSet_eq]

/-- A finite matching is maximum if and only if its edge-set `ncard` equals the matching number. -/
theorem isMaximumMatching_iff_ncard_edgeSet_eq (hfin : M.edgeSet.Finite) :
    M.IsMaximumMatching ↔ M.IsMatching ∧ (M.edgeSet.ncard : ℕ∞) = G.matchingNum := by
  rw [isMaximumMatching_iff_encard_edgeSet_eq, hfin.cast_ncard_eq]

/-- Whenever the matching number is finite, a matching is maximum if and only if it maximizes
`M.edgeSet.ncard` among all matchings. -/
theorem isMaximumMatching_iff_ncard_edgeSet_le (h : G.matchingNum ≠ ⊤) :
    M.IsMaximumMatching ↔
      M.IsMatching ∧ ∀ ⦃M' : G.Subgraph⦄, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard := by
  rw [isMaximumMatching_def]
  refine and_congr_right fun hM ↦ ⟨fun hmax M' hM' ↦
    (isMaximumMatching_def.2 ⟨hM, hmax⟩).le_ncard_edgeSet hM'
      (hM.finite_edgeSet_of_matchingNum_ne_top h),
    fun hmax M' hM' ↦ (Set.encard_le_encard_iff_ncard_le_ncard
      (hM'.finite_edgeSet_of_matchingNum_ne_top h)
      (hM.finite_edgeSet_of_matchingNum_ne_top h)).2 (hmax hM')⟩

/-- The edge-set `ncard` of a finite maximum matching is the greatest `ncard` among all
matchings. -/
theorem IsMaximumMatching.isGreatest_ncard_edgeSet (hM : M.IsMaximumMatching)
    (hfin : M.edgeSet.Finite) :
    IsGreatest {n : ℕ | ∃ M' : G.Subgraph, M'.IsMatching ∧ M'.edgeSet.ncard = n}
      M.edgeSet.ncard :=
  ⟨⟨M, hM.1, rfl⟩, fun _ ⟨_, hM', hM'n⟩ ↦ hM'n ▸ hM.le_ncard_edgeSet hM' hfin⟩

/-- Any two maximum matchings have vertex sets of the same `Set.ncard`. -/
theorem IsMaximumMatching.ncard_verts_eq (hM : M.IsMaximumMatching)
    (hM' : M'.IsMaximumMatching) : M.verts.ncard = M'.verts.ncard := by
  rw [hM.isMatching.ncard_verts, hM'.isMatching.ncard_verts, hM.ncard_edgeSet_eq_toNat,
    hM'.ncard_edgeSet_eq_toNat]

/-- A matching whose vertex set has `Set.ncard` at least that of a finite maximum matching is a
maximum matching. -/
theorem IsMatching.isMaximumMatching_of_ncard_verts_le (hM' : M'.IsMatching)
    (hM : M.IsMaximumMatching) (hfin : M.edgeSet.Finite) (h : M.verts.ncard ≤ M'.verts.ncard) :
    M'.IsMaximumMatching := by
  have hle := hM.le_ncard_edgeSet hM' hfin
  rw [hM.isMatching.ncard_verts, hM'.ncard_verts] at h
  refine (isMaximumMatching_iff_ncard_edgeSet_eq
    (hfin.finite_of_encard_le (hM.le_encard_edgeSet hM'))).mpr ⟨hM', ?_⟩
  rw [← hM.encard_edgeSet_eq, ← hfin.cast_ncard_eq, Nat.cast_inj]
  omega

/-- On a finite vertex type, a matching `M'` has one edge fewer than the matching number exactly
when it has two vertices fewer than a maximum matching `M`. -/
theorem IsMatching.encard_edgeSet_add_one_eq_matchingNum_iff [Finite V] (hM' : M'.IsMatching)
    (hM : M.IsMaximumMatching) :
    M'.edgeSet.encard + 1 = G.matchingNum ↔ M'.verts.ncard + 2 = M.verts.ncard := by
  rw [← hM.encard_edgeSet_eq, ← (toFinite M'.edgeSet).cast_ncard_eq,
    ← (toFinite M.edgeSet).cast_ncard_eq, hM'.ncard_verts, hM.isMatching.ncard_verts]
  norm_cast
  omega

end Subgraph

/-- Mapping a subgraph along a graph isomorphism preserves maximum matchings. -/
@[simp]
theorem Iso.isMaximumMatching_map (f : G ≃g H) (M : G.Subgraph) :
    (M.map f.toHom).IsMaximumMatching ↔ M.IsMaximumMatching := by
  rw [Subgraph.isMaximumMatching_iff_encard_edgeSet_eq,
    Subgraph.isMaximumMatching_iff_encard_edgeSet_eq,
    Subgraph.Iso.isMatching_map, Subgraph.encard_edgeSet_map f.toHom M f.injective.injOn,
    matchingNum_congr f]

/-- Every simple graph with finite matching number admits a maximum matching. -/
theorem exists_isMaximumMatching (hfin : G.matchingNum ≠ ⊤) :
    ∃ M : G.Subgraph, M.IsMaximumMatching :=
  let ⟨M, hM, hMeq⟩ := G.matchingNum_exists hfin
  ⟨M, Subgraph.isMaximumMatching_iff_encard_edgeSet_eq.mpr ⟨hM, hMeq⟩⟩

/-! ### Maximum matchings of a disjoint sum -/

/-- The matching number of a disjoint sum is the sum of the matching numbers. -/
@[simp]
theorem matchingNum_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).matchingNum = G.matchingNum + H.matchingNum := by
  refine le_antisymm (matchingNum_le_iff.2 fun M hM ↦ ?_) ?_
  · obtain ⟨⟨A, B⟩, rfl⟩ := (G.subgraphSumEquiv H).symm.surjective M
    obtain ⟨hA, hB⟩ := isMatching_subgraphSumEquiv_symm_iff.1 hM
    rw [encard_edgeSet_subgraphSumEquiv_symm]
    exact add_le_add hA.encard_edgeSet_le_matchingNum hB.encard_edgeSet_le_matchingNum
  · rw [matchingNum_def G, matchingNum_def H]
    refine ENat.biSup_add_biSup_le' ⟨⊥, Subgraph.isMatching_bot⟩ ⟨⊥, Subgraph.isMatching_bot⟩
      fun A hA B hB ↦ ?_
    rw [← encard_edgeSet_subgraphSumEquiv_symm]
    exact (isMatching_subgraphSumEquiv_symm_iff.2 ⟨hA, hB⟩).encard_edgeSet_le_matchingNum

/-- For graphs `G` and `H` with finite matching numbers, the subgraph of `G ⊕g H` assembled from
subgraphs `A` of `G` and `B` of `H` is a maximum matching if and only if `A` and `B` are. -/
theorem isMaximumMatching_subgraphSumEquiv_symm_iff {A : G.Subgraph} {B : H.Subgraph}
    (hG : G.matchingNum ≠ ⊤) (hH : H.matchingNum ≠ ⊤) :
    ((G.subgraphSumEquiv H).symm (A, B)).IsMaximumMatching ↔
      A.IsMaximumMatching ∧ B.IsMaximumMatching := by
  simp only [Subgraph.isMaximumMatching_iff_encard_edgeSet_eq, isMatching_subgraphSumEquiv_symm_iff,
    encard_edgeSet_subgraphSumEquiv_symm, matchingNum_sum]
  refine ⟨fun ⟨⟨hA, hB⟩, h⟩ ↦ ?_, fun ⟨⟨hA, hA'⟩, hB, hB'⟩ ↦ ⟨⟨hA, hB⟩, by rw [hA', hB']⟩⟩
  have hle := hA.encard_edgeSet_le_matchingNum
  have hle' := hB.encard_edgeSet_le_matchingNum
  lift G.matchingNum to ℕ using hG with g
  lift H.matchingNum to ℕ using hH with k
  lift A.edgeSet.encard to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top g) hle with a
  lift B.edgeSet.encard to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle' with b
  norm_cast at h hle hle' ⊢
  exact ⟨⟨hA, by omega⟩, hB, by omega⟩

/-! ### Weak duality and optimality certificates -/

section Certificates

variable {M : G.Subgraph} {c : Set V}

/-- A matching whose edge-set `Set.encard` equals the `Set.encard` of some vertex cover (in
`ℕ∞`) is a maximum matching. -/
theorem Subgraph.IsMatching.isMaximumMatching_of_encard_edgeSet_eq (hM : M.IsMatching)
    (hc : G.IsVertexCover c) (h : M.edgeSet.encard = c.encard) : M.IsMaximumMatching :=
  Subgraph.isMaximumMatching_iff_encard_edgeSet_eq.mpr
    ⟨hM, hM.encard_edgeSet_eq_matchingNum_of_isVertexCover hc h⟩

/-- A vertex cover whose `Set.encard` equals the edge-set `Set.encard` of some matching (in `ℕ∞`)
is a minimum vertex cover. -/
theorem IsVertexCover.isMinimumVertexCover_of_encard_eq (hc : G.IsVertexCover c) (hM : M.IsMatching)
    (h : M.edgeSet.encard = c.encard) : G.IsMinimumVertexCover c :=
  isMinimumVertexCover_iff_encard_eq.mpr
    ⟨hc, hc.encard_eq_vertexCoverNum_of_isMatching hM h⟩

/-- For a finite vertex cover `c`, equality of `encard` with a matching `M` is equivalent to
equality of `ncard`, since weak duality forces `M.edgeSet` to be finite. -/
theorem Subgraph.IsMatching.encard_edgeSet_eq_iff_ncard_edgeSet_eq (hM : M.IsMatching)
    (hc : G.IsVertexCover c) (hfin : c.Finite) :
    M.edgeSet.encard = c.encard ↔ M.edgeSet.ncard = c.ncard :=
  Set.encard_eq_encard_iff_ncard_eq_ncard (hM.finite_edgeSet_of_isVertexCover hc hfin) hfin

/-- A matching whose edge-set `ncard` equals the `ncard` of a finite vertex cover is a maximum
matching. -/
theorem Subgraph.IsMatching.isMaximumMatching_of_ncard_edgeSet_eq (hM : M.IsMatching)
    (hc : G.IsVertexCover c) (hfin : c.Finite) (h : M.edgeSet.ncard = c.ncard) :
    M.IsMaximumMatching :=
  hM.isMaximumMatching_of_encard_edgeSet_eq hc
    ((hM.encard_edgeSet_eq_iff_ncard_edgeSet_eq hc hfin).2 h)

/-- A finite vertex cover whose `ncard` equals the edge-set `ncard` of a matching is a minimum
vertex cover. -/
theorem IsVertexCover.isMinimumVertexCover_of_ncard_eq (hc : G.IsVertexCover c) (hM : M.IsMatching)
    (hfin : c.Finite) (h : M.edgeSet.ncard = c.ncard) : G.IsMinimumVertexCover c :=
  hc.isMinimumVertexCover_of_encard_eq hM
    ((hM.encard_edgeSet_eq_iff_ncard_edgeSet_eq hc hfin).2 h)

/-- Whenever `G.matchingNum = G.vertexCoverNum`, every maximum matching has the same edge-set
extended cardinality as every minimum vertex cover has vertices. -/
theorem Subgraph.IsMaximumMatching.encard_edgeSet_eq_of_isMinimumVertexCover_of_matchingNum_eq
    (hM : M.IsMaximumMatching) (hc : G.IsMinimumVertexCover c)
    (h : G.matchingNum = G.vertexCoverNum) :
    M.edgeSet.encard = c.encard := by
  rw [hM.encard_edgeSet_eq, hc.encard_eq, h]

/-- Whenever `G.matchingNum = G.vertexCoverNum` and `G.matchingNum ≠ ⊤`, `G` admits a maximum
matching and a minimum vertex cover of equal extended cardinality. -/
theorem exists_isMaximumMatching_isMinimumVertexCover_encard_eq_of_matchingNum_eq
    (h : G.matchingNum = G.vertexCoverNum) (hfin : G.matchingNum ≠ ⊤) :
    ∃ (M : G.Subgraph) (c : Set V), M.IsMaximumMatching ∧ G.IsMinimumVertexCover c ∧
      M.edgeSet.encard = c.encard := by
  obtain ⟨M, hM⟩ := G.exists_isMaximumMatching hfin
  obtain ⟨c, hc⟩ := G.exists_isMinimumVertexCover
  exact ⟨M, c, hM, hc,
    hM.encard_edgeSet_eq_of_isMinimumVertexCover_of_matchingNum_eq hc h⟩

/-- Whenever `G.matchingNum = G.vertexCoverNum`, a matching is maximum if and only if some vertex
cover has the same extended cardinality. -/
theorem Subgraph.isMaximumMatching_iff_exists_isVertexCover_encard_eq_of_matchingNum_eq
    (h : G.matchingNum = G.vertexCoverNum) :
    M.IsMaximumMatching ↔
      M.IsMatching ∧ ∃ c : Set V, G.IsVertexCover c ∧ M.edgeSet.encard = c.encard := by
  refine ⟨fun hM ↦ ⟨hM.isMatching, ?_⟩, fun ⟨hM, _, hc, hcard⟩ ↦
    hM.isMaximumMatching_of_encard_edgeSet_eq hc hcard⟩
  obtain ⟨c, hc⟩ := G.exists_isMinimumVertexCover
  exact ⟨c, hc.isVertexCover,
    hM.encard_edgeSet_eq_of_isMinimumVertexCover_of_matchingNum_eq hc h⟩

/-- Whenever `G.matchingNum = G.vertexCoverNum` and `G.matchingNum ≠ ⊤`, a vertex cover is minimum
if and only if some matching has the same extended cardinality. -/
theorem isMinimumVertexCover_iff_exists_isMatching_encard_eq_of_matchingNum_eq
    (h : G.matchingNum = G.vertexCoverNum) (hfin : G.matchingNum ≠ ⊤) :
    G.IsMinimumVertexCover c ↔
      G.IsVertexCover c ∧ ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.encard = c.encard := by
  refine ⟨fun hc ↦ ⟨hc.isVertexCover, ?_⟩, fun ⟨hc, _, hM, hcard⟩ ↦
    hc.isMinimumVertexCover_of_encard_eq hM hcard⟩
  obtain ⟨M, hM⟩ := G.exists_isMaximumMatching hfin
  exact ⟨M, hM.isMatching,
    hM.encard_edgeSet_eq_of_isMinimumVertexCover_of_matchingNum_eq hc h⟩

/-- Whenever `G.matchingNum = G.vertexCoverNum` and `G.matchingNum ≠ ⊤`, a matching is maximum
if and only if some finite vertex cover has the same `ncard`. -/
theorem Subgraph.isMaximumMatching_iff_exists_isVertexCover_ncard_eq_of_matchingNum_eq
    (h : G.matchingNum = G.vertexCoverNum) (hfin : G.matchingNum ≠ ⊤) :
    M.IsMaximumMatching ↔
      M.IsMatching ∧ ∃ c : Set V, G.IsVertexCover c ∧ c.Finite ∧ M.edgeSet.ncard = c.ncard := by
  rw [Subgraph.isMaximumMatching_iff_exists_isVertexCover_encard_eq_of_matchingNum_eq h]
  refine and_congr_right fun hM ↦ exists_congr fun c ↦ ?_
  have hMfin : M.edgeSet.Finite := hM.finite_edgeSet_of_matchingNum_ne_top hfin
  refine ⟨fun ⟨hc, heq⟩ ↦ ?_, fun ⟨hc, hcf, heq⟩ ↦ ?_⟩
  · have hcf : c.Finite := Set.encard_lt_top_iff.1 (heq ▸ hMfin.encard_lt_top)
    exact ⟨hc, hcf, (Set.encard_eq_encard_iff_ncard_eq_ncard hMfin hcf).1 heq⟩
  · exact ⟨hc, (Set.encard_eq_encard_iff_ncard_eq_ncard hMfin hcf).2 heq⟩

/-- Whenever `G.matchingNum = G.vertexCoverNum`, a finite vertex cover is minimum if and only if
some matching has the same `ncard`. -/
theorem isMinimumVertexCover_iff_exists_isMatching_ncard_eq_of_matchingNum_eq
    (h : G.matchingNum = G.vertexCoverNum) (hfin : c.Finite) :
    G.IsMinimumVertexCover c ↔
      G.IsVertexCover c ∧ ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = c.ncard := by
  refine ⟨fun hc ↦ ?_, fun ⟨hc, _, hM, hcard⟩ ↦ hc.isMinimumVertexCover_of_ncard_eq hM hfin hcard⟩
  have hMfin : G.matchingNum ≠ ⊤ :=
    ne_top_of_le_ne_top hfin.encard_lt_top.ne (h ▸ hc.isVertexCover.vertexCoverNum_le)
  rw [isMinimumVertexCover_iff_exists_isMatching_encard_eq_of_matchingNum_eq h hMfin] at hc
  exact ⟨hc.1, let ⟨M, hM, heq⟩ := hc.2; ⟨M, hM,
    (hM.encard_edgeSet_eq_iff_ncard_edgeSet_eq hc.1 hfin).1 heq⟩⟩

end Certificates

end SimpleGraph
