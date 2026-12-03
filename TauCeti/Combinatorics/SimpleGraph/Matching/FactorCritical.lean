/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.SimpleGraph.Matching.Berge

/-!
# Factor-critical sets and Gallai's lemma

A set `S` of vertices of a simple graph `G` is *factor-critical* if it is nonempty and, for every
`v ∈ S`, some matching of `G` has vertex set exactly `S \ {v}`. Such a matching only uses edges of
`G` with both ends in `S`, so this says that the subgraph induced on `S` is factor-critical in the
usual sense: it is nonempty, and deleting any one of its vertices leaves a graph with a perfect
matching. The graph `G` itself is factor-critical when `Set.univ` is.

Factor-critical graphs are the building blocks of the Gallai–Edmonds structure theorem: the
components of the subgraph on the vertices missed by some maximum matching are factor-critical.
Gallai's lemma, proved here, is the criterion used to recognise them: a finite graph is
factor-critical exactly when it is connected and each of its vertices is missed by some maximum
matching.

## Main definitions

* `SimpleGraph.IsFactorCriticalOn G S`: the set `S` of vertices of `G` is factor-critical.

## Main results

* `SimpleGraph.isFactorCriticalOn_univ_induce_iff`: `S` is factor-critical in `G` exactly when the
  induced graph `G.induce S` is factor-critical.
* `SimpleGraph.IsFactorCriticalOn.odd_ncard` and `SimpleGraph.IsFactorCriticalOn.connected_induce`:
  a finite factor-critical set has odd size and induces a connected subgraph.
* `SimpleGraph.IsClique.isFactorCriticalOn_iff`: a finite clique is factor-critical exactly when it
  has odd size.
* `SimpleGraph.Subgraph.IsMaximumMatching.eq_of_notMem_verts`: in a finite connected graph in
  which every vertex is missed by some maximum matching, every maximum matching misses at most one
  vertex.
* `SimpleGraph.isFactorCriticalOn_univ_iff`: **Gallai's lemma**.

## Implementation notes

For the converse half of Gallai's lemma, suppose a maximum matching `M` misses two vertices `a` and
`b`, chosen with `G.dist a b` least. They are not adjacent, as `M` cannot be enlarged, so the
neighbour `t` of `a` on a shortest path to `b` is closer to both. Some maximum matching `N` misses
`t`. While `M` matches a vertex `x ≠ t` that `N` misses, the `M`-partner `y` of `x` is matched by
`N`, to `z` say, and trading the edge `yz` for `xy` gives a maximum matching that still misses `t`
and shares one more edge with `M`. The process ends with a maximum matching that misses `t` and
matches every vertex of `M` other than `t`; having as many vertices as `M`, it misses `a` or `b`,
which contradicts the choice of `a` and `b`.

## References

* T. Gallai, *Neuer Beweis eines Tutte'schen Satzes*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 8
  (1963), 135–139.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017, Chapter 2, p. 45.
* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes (2017), second half of the
  proof of Theorem 5.1, p. 79.
-/

public section

open Set

open scoped symmDiff

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

/-! ### Factor-critical sets -/

/-- A set `S` of vertices of `G` is *factor-critical* if it is nonempty and, for every `v ∈ S`,
some matching of `G` has vertex set exactly `S \ {v}`; equivalently
(`SimpleGraph.isFactorCriticalOn_univ_induce_iff`), the induced graph `G.induce S` is nonempty and
deleting any one of its vertices leaves a graph with a perfect matching. -/
def IsFactorCriticalOn (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = S \ {v}

/-- Unfolds `SimpleGraph.IsFactorCriticalOn`. -/
theorem isFactorCriticalOn_iff :
    G.IsFactorCriticalOn S ↔
      S.Nonempty ∧ ∀ v ∈ S, ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = S \ {v} :=
  Iff.rfl

/-- A factor-critical set is nonempty. -/
theorem IsFactorCriticalOn.nonempty (h : G.IsFactorCriticalOn S) : S.Nonempty :=
  h.1

/-- For every vertex `v` of a factor-critical set `S`, some matching has vertex set `S \ {v}`. -/
theorem IsFactorCriticalOn.exists_isMatching (h : G.IsFactorCriticalOn S) {v : V} (hv : v ∈ S) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = S \ {v} :=
  h.2 v hv

/-- The empty set is not factor-critical. -/
@[simp]
theorem not_isFactorCriticalOn_empty : ¬G.IsFactorCriticalOn ∅ :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- A single vertex is factor-critical: the empty subgraph is a matching with no vertices. -/
@[simp]
theorem isFactorCriticalOn_singleton (v : V) : G.IsFactorCriticalOn {v} :=
  ⟨singleton_nonempty v, fun w hw ↦ ⟨⊥, Subgraph.isMatching_bot, by simp [eq_of_mem_singleton hw]⟩⟩

/-- A set `S` is factor-critical in `G` if and only if the graph `G.induce S` induced on it is
factor-critical. -/
theorem isFactorCriticalOn_univ_induce_iff :
    (G.induce S).IsFactorCriticalOn univ ↔ G.IsFactorCriticalOn S := by
  refine ⟨fun ⟨⟨v, _⟩, h⟩ ↦ ⟨⟨v, v.property⟩, fun v hv ↦ ?_⟩, fun ⟨⟨v, hv⟩, h⟩ ↦
    ⟨⟨⟨v, hv⟩, mem_univ _⟩, fun v _ ↦ ?_⟩⟩
  · obtain ⟨M, hM, hMv⟩ := h ⟨v, hv⟩ (mem_univ _)
    refine ⟨(G.subgraphInduceEquiv S M).val, isMatching_subgraphInduceEquiv_iff.mpr hM, ?_⟩
    ext w
    simp only [subgraphInduceEquiv_apply_coe, Subgraph.map_verts, hMv]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.property, fun h ↦ hw.2 (Subtype.ext h)⟩
    · rintro ⟨hwS, hwv⟩
      exact ⟨⟨w, hwS⟩, ⟨mem_univ _, fun h ↦ hwv (congrArg Subtype.val h)⟩, rfl⟩
  · obtain ⟨M, hM, hMv⟩ := h v v.property
    have hMS : M.verts ⊆ S := hMv ▸ sdiff_subset
    refine ⟨(G.subgraphInduceEquiv S).symm ⟨M, hMS⟩, ?_, ?_⟩
    · rw [← isMatching_subgraphInduceEquiv_iff, Equiv.apply_symm_apply]
      exact hM
    · ext w
      simp [subgraphInduceEquiv_symm_apply, hMv, Subtype.ext_iff]

/-- A finite factor-critical set has odd size. -/
theorem IsFactorCriticalOn.odd_ncard (h : G.IsFactorCriticalOn S) (hS : S.Finite) :
    Odd S.ncard := by
  obtain ⟨v, hv⟩ := h.nonempty
  obtain ⟨M, hM, hMv⟩ := h.exists_isMatching hv
  have hcard := hM.ncard_verts
  rw [hMv] at hcard
  rw [← ncard_sdiff_singleton_add_one hv hS, hcard]
  exact odd_two_mul_add_one _

/-- A finite factor-critical set induces a connected subgraph. -/
theorem IsFactorCriticalOn.connected_induce (h : G.IsFactorCriticalOn S) (hS : S.Finite) :
    (G.induce S).Connected := by
  have : Nonempty S := h.nonempty.to_subtype
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  -- The vertices reachable from `x` in `G.induce S`; this set contains `x` but not `y`.
  set K : Set V := {a | ∃ ha : a ∈ S, (G.induce S).Reachable x ⟨a, ha⟩}
  have hKS : K ⊆ S := fun a ha ↦ ha.1
  have hx : (x : V) ∈ K := ⟨x.property, Reachable.refl _⟩
  have hy : (y : V) ∉ K := fun ⟨_, hr⟩ ↦ hxy hr
  -- Deleting a vertex `v` of `S`, the vertices of `K` other than `v` are matched among themselves.
  have heven (v : V) (hv : v ∈ S) : Even (K \ {v}).ncard := by
    obtain ⟨M, hM, hMv⟩ := h.exists_isMatching hv
    refine hM.even_ncard_of_forall_adj_mem (hMv ▸ sdiff_subset_sdiff_left hKS)
      fun a b ⟨⟨haS, hxa⟩, _⟩ hab ↦ ?_
    have hb : b ∈ S \ {v} := hMv ▸ hab.snd_mem
    exact ⟨⟨hb.1, hxa.trans (Adj.reachable (induce_adj.mpr (M.adj_sub hab)))⟩, hb.2⟩
  have hy' := heven y y.property
  rw [sdiff_singleton_eq_self hy, ← ncard_sdiff_singleton_add_one hx (hS.subset hKS)] at hy'
  exact Nat.not_even_iff_odd.mpr (heven x x.property).add_one hy'

/-- A finite clique is factor-critical if and only if it has odd size. -/
theorem IsClique.isFactorCriticalOn_iff (hc : G.IsClique S) (hS : S.Finite) :
    G.IsFactorCriticalOn S ↔ Odd S.ncard := by
  refine ⟨fun h ↦ h.odd_ncard hS, fun hodd ↦
    ⟨nonempty_of_ncard_ne_zero hodd.pos.ne', fun v hv ↦ ?_⟩⟩
  rw [← ncard_sdiff_singleton_add_one hv hS, Nat.odd_add_one, Nat.not_odd_iff_even] at hodd
  obtain ⟨M, hMv, hM⟩ := ((hc.subset sdiff_subset).even_iff_exists_isMatching hS.sdiff).mp hodd
  exact ⟨M, hM, hMv⟩

/-! ### Gallai's lemma -/

namespace Subgraph

variable [Finite V] {M N : G.Subgraph}

/-- In a maximum matching `N` of a finite graph, let `x` be a vertex missed by `N`, adjacent to a
vertex `y` that `N` matches to `z`. Trading the edge `yz` for `xy` gives a maximum matching, whose
vertices are those of `N` with `z` replaced by `x`. -/
private lemma IsMaximumMatching.exists_exchange (hN : N.IsMaximumMatching) {x y z : V}
    (hxN : x ∉ N.verts) (hxy : G.Adj x y) (hyz : N.Adj y z) :
    ∃ N' : G.Subgraph, N'.IsMaximumMatching ∧ N'.verts = insert x (N.verts \ {z}) ∧
      N'.edgeSet = N.edgeSet ∆ {s(x, y), s(y, z)} := by
  have hxz : x ≠ z := fun h ↦ hxN (h ▸ hyz.snd_mem)
  have hNx (w : V) : ¬N.Adj x w := fun h ↦ hxN h.fst_mem
  let p : G.Walk x z := .cons hxy (.cons (N.adj_sub hyz) .nil)
  have hp : p.IsPath := by
    simp [p, Walk.cons_isPath_iff, hxy.ne, (N.adj_sub hyz).ne, hxz]
  -- The path `x y z` alternates with respect to `N`: its edge `yz` lies in `N` and `xy` does not.
  have halt : p.toSubgraph.spanningCoe.IsAlternating N.spanningCoe := by
    intro v w w' hww' hw hw'
    simp only [spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges, p, Walk.edges_cons,
      Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at hw hw' ⊢
    grind [N.adj_comm]
  have hzy : N.Adj z p.penultimate := by simpa [p] using hyz.symm
  have hN' := hN.isMatching.symmDiffEdges_toSubgraph hp halt (absurd · hxN) fun _ ↦ hzy
  have hverts := hN.isMatching.verts_symmDiffEdges_toSubgraph hp hxz halt hxN hzy
  refine ⟨_, ?_, hverts, ?_⟩
  · -- The exchange keeps the number of vertices, so the number of edges.
    refine (isMaximumMatching_iff_ncard_edgeSet_eq (toFinite _)).mpr ⟨hN', ?_⟩
    rw [← hN.encard_edgeSet_eq, ← (toFinite N.edgeSet).cast_ncard_eq, Nat.cast_inj]
    have h1 := hN'.ncard_verts
    have h2 := hN.isMatching.ncard_verts
    rw [hverts, ncard_insert_of_notMem (show x ∉ N.verts \ {z} from fun h ↦ hxN h.1),
      ncard_sdiff_singleton_add_one hyz.snd_mem] at h1
    omega
  · rw [edgeSet_symmDiffEdges, Walk.edgeSet_toSubgraph]
    congr 1
    ext e
    simp [p, Walk.edgeSet]

/-- Let `M` and `N` be maximum matchings of a finite graph, and `t` a vertex missed by `N`. Some
maximum matching misses `t` and matches every vertex of `M` other than `t`. -/
private lemma IsMaximumMatching.exists_sdiff_subset (hM : M.IsMaximumMatching)
    (hN : N.IsMaximumMatching) {t : V} (ht : t ∉ N.verts) :
    ∃ N' : G.Subgraph, N'.IsMaximumMatching ∧ t ∉ N'.verts ∧ M.verts \ {t} ⊆ N'.verts := by
  induction hn : (M.edgeSet \ N.edgeSet).ncard using Nat.strong_induction_on generalizing N with
  | _ n ih =>
  by_cases hsub : M.verts \ {t} ⊆ N.verts
  · exact ⟨N, hN, ht, hsub⟩
  obtain ⟨x, ⟨hxM, hxt⟩, hxN⟩ := not_subset.mp hsub
  obtain ⟨y, hxy, -⟩ := hM.isMatching hxM
  -- The `M`-partner `y` of `x` is matched by `N`, since `N` is a maximal matching.
  have hyN : y ∈ N.verts :=
    ((maximal_isMatching_iff.mp (hN.maximal (toFinite _))).2 (M.adj_sub hxy)).resolve_left hxN
  obtain ⟨z, hyz, -⟩ := hN.isMatching hyN
  obtain ⟨N', hN', hverts, hedges⟩ := hN.exists_exchange hxN (M.adj_sub hxy) hyz
  have htx : t ≠ x := fun h ↦ hxt (h ▸ rfl)
  refine ih _ ?_ hN' (by simp [hverts, ht, htx]) rfl
  -- The exchange adds the edge `xy` of `M` and removes the edge `yz`, which is not in `M`.
  have hxyN : s(x, y) ∉ N.edgeSet := fun h ↦ hxN (Subgraph.mem_edgeSet.mp h).fst_mem
  have hyzM : s(y, z) ∉ M.edgeSet := fun h ↦ hxN <|
    (hM.isMatching.eq_of_adj_left hxy.symm (Subgraph.mem_edgeSet.mp h)) ▸ hyz.snd_mem
  rw [← hn]
  refine ncard_lt_ncard ⟨fun e ⟨heM, heN'⟩ ↦ ⟨heM, fun heN ↦ ?_⟩, fun h ↦ ?_⟩
  · have he : e ∈ ({s(x, y), s(y, z)} : Set (Sym2 V)) := by
      by_contra he
      exact heN' (hedges ▸ Or.inl ⟨heN, he⟩)
    rcases he with rfl | rfl
    exacts [hxyN heN, hyzM heM]
  · have := (h ⟨Subgraph.mem_edgeSet.mpr hxy, hxyN⟩).2
    rw [hedges, mem_symmDiff] at this
    simp [hxyN] at this

/-- In a finite connected graph in which every vertex is missed by some maximum matching, every
maximum matching misses at most one vertex. -/
theorem IsMaximumMatching.eq_of_notMem_verts (hconn : G.Connected)
    (hD : ∀ v, ∃ N : G.Subgraph, N.IsMaximumMatching ∧ v ∉ N.verts)
    (hM : M.IsMaximumMatching) {a b : V} (ha : a ∉ M.verts) (hb : b ∉ M.verts) : a = b := by
  induction hd : G.dist a b using Nat.strong_induction_on generalizing M a b with
  | _ d ih =>
  by_contra hab
  have hnadj : ¬G.Adj a b := fun h ↦
    ((maximal_isMatching_iff.mp (hM.maximal (toFinite _))).2 h).elim ha hb
  have hd1 : 1 < d := hd ▸ hconn.one_lt_dist_of_ne_of_not_adj hab hnadj
  -- The neighbour `t` of `a` on a shortest path to `b` is closer than `d` to both.
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
  have hnil : ¬p.Nil := Walk.not_nil_of_ne hab
  have hat : G.Adj a p.snd := p.adj_snd hnil
  have hta : G.dist p.snd a < d := by
    rw [dist_comm, dist_eq_one_iff_adj.mpr hat]
    exact hd1
  have htb : G.dist p.snd b < d := by
    have := p.length_tail_add_one hnil
    exact (dist_le p.tail).trans_lt (by omega)
  obtain ⟨N, hN, htN⟩ := hD p.snd
  obtain ⟨N', hN', htN', hsub⟩ := hM.exists_sdiff_subset hN htN
  -- `N'` has as many vertices as `M` and contains `M.verts \ {t}`, so it misses `a` or `b`.
  by_cases haN' : a ∈ N'.verts
  · by_cases hbN' : b ∈ N'.verts
    · have hcard : N'.verts.ncard = M.verts.ncard := by
        rw [hN'.isMatching.ncard_verts, hM.isMatching.ncard_verts, hN'.ncard_edgeSet_eq_toNat,
          hM.ncard_edgeSet_eq_toNat]
      have h1 := ncard_le_ncard (insert_subset haN' (insert_subset hbN' hsub))
      rw [ncard_insert_of_notMem (by simp [hab, ha]), ncard_insert_of_notMem (by simp [hb])] at h1
      have h2 := ncard_le_ncard_sdiff_add_ncard M.verts {p.snd}
      rw [ncard_singleton] at h2
      omega
    · exact hnadj ((ih _ htb hN' htN' hbN' rfl) ▸ hat)
  · exact hat.ne (ih _ hta hN' htN' haN' rfl).symm

end Subgraph

/-- **Gallai's lemma.** A finite graph is factor-critical if and only if it is connected and each
of its vertices is missed by some maximum matching. -/
theorem isFactorCriticalOn_univ_iff [Finite V] :
    G.IsFactorCriticalOn univ ↔
      G.Connected ∧ ∀ v, ∃ M : G.Subgraph, M.IsMaximumMatching ∧ v ∉ M.verts := by
  refine ⟨fun h ↦ ⟨(induceUnivIso G).connected_iff.mp (h.connected_induce (toFinite _)),
    fun v ↦ ?_⟩, fun ⟨hconn, hD⟩ ↦ ⟨@univ_nonempty _ hconn.nonempty, fun v _ ↦ ?_⟩⟩
  · -- A matching missing only `v` is maximum, as `Nat.card V` is odd.
    obtain ⟨M, hM, hMv⟩ := h.exists_isMatching (mem_univ v)
    refine ⟨M, (Subgraph.isMaximumMatching_iff_ncard_edgeSet_le matchingNum_ne_top_of_finite).mpr
      ⟨hM, fun M' hM' ↦ ?_⟩, by simp [hMv]⟩
    obtain ⟨k, hk⟩ := h.odd_ncard (toFinite _)
    have h1 := hM.ncard_verts
    rw [hMv] at h1
    have h2 := ncard_sdiff_singleton_add_one (mem_univ v) (toFinite univ)
    have h3 := hM'.ncard_verts
    have h4 := ncard_le_ncard (subset_univ M'.verts)
    omega
  · obtain ⟨M, hM, hv⟩ := hD v
    refine ⟨M, hM.isMatching, ext fun w ↦ ⟨fun hw ↦ ⟨mem_univ w, fun h ↦ hv (h ▸ hw)⟩,
      fun ⟨_, hwv⟩ ↦ ?_⟩⟩
    by_contra hw
    exact hwv (hM.eq_of_notMem_verts hconn hD hw hv)

end SimpleGraph
