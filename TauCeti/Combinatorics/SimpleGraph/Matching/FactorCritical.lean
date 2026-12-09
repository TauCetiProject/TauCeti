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
* R. Diestel, *Graph Theory*, 6th ed., Springer, 2025, Chapter 2, p. 45 (definition of
  factor-critical graphs).
* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes (2017), second half of the
  proof of Theorem 5.1, p. 79.
-/

public section

open Set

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
@[simp]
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
    · have hcard := hN'.ncard_verts_eq hM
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
  · -- A matching missing only `v` is maximum: as `Nat.card V` is odd, a maximum matching `M₀`
    -- has at most `Nat.card V - 1` vertices.
    obtain ⟨M, hM, hMv⟩ := h.exists_isMatching (mem_univ v)
    obtain ⟨M₀, hM₀⟩ := G.exists_isMaximumMatching matchingNum_ne_top_of_finite
    refine ⟨M, hM.isMaximumMatching_of_ncard_verts_le hM₀ (toFinite _) ?_, by simp [hMv]⟩
    obtain ⟨k, hk⟩ := h.odd_ncard (toFinite _)
    have h1 := ncard_sdiff_singleton_add_one (mem_univ v) (toFinite univ)
    have h2 := hM₀.isMatching.ncard_verts
    have h3 := ncard_le_ncard (subset_univ M₀.verts)
    rw [hMv]
    omega
  · obtain ⟨M, hM, hv⟩ := hD v
    refine ⟨M, hM.isMatching, ext fun w ↦ ⟨fun hw ↦ ⟨mem_univ w, fun h ↦ hv (h ▸ hw)⟩,
      fun ⟨_, hwv⟩ ↦ ?_⟩⟩
    by_contra hw
    exact hwv (hM.eq_of_notMem_verts hconn hD hw hv)

end SimpleGraph
