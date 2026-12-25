/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Basic lemmas for simple graphs

This file supplements `Mathlib.Combinatorics.SimpleGraph.Basic` with properties of
`SimpleGraph.fromRel` and characterizations of adjacency and edge sets for the symmetric difference
`G₁ ∆ G₂` of two simple graphs. It also identifies complete-graph edges with two-element
finite sets, and full support with the absence of isolated vertices.

## Main results

* `SimpleGraph.lt_iff_lt_of_adj`: on a graph with linearly ordered vertices, a labelling that
  increases along every edge keeps the order of the endpoints of every edge.
* `SimpleGraph.topEdgeSetEquivFinsetCardTwo`: complete-graph edges correspond to two-element
  finite sets.

* `SimpleGraph.fromRel_monotone`: inclusion of relations gives inclusion of their graphs.
* `Std.Symm.fromRel_adj` and `Std.Symm.fromEdgeSet_fromRel`: for symmetric relations,
  adjacency means being related and distinct, and the unordered pairs give the same graph.
  For setoids, `Setoid.fromRel_adj`, `Setoid.fromRel_bot` and `Setoid.fromRel_top` simplify
  adjacency and the graphs of the discrete and indiscrete partitions.
* `SimpleGraph.fromRel_adj_self` and `SimpleGraph.fromRel_ite_ne_one`: recovering a simple graph
  from its own adjacency relation or from a `{1, t}` edge indicator (`t ≠ 1`) via
  `SimpleGraph.fromRel`.
* `SimpleGraph.symmDiff_adj` and `SimpleGraph.edgeSet_symmDiff`: adjacency in `G₁ ∆ G₂` is given by
  `Xor`, and `(G₁ ∆ G₂).edgeSet = G₁.edgeSet ∆ G₂.edgeSet`.
* `SimpleGraph.neighborSet_ne_singleton_self` and
  `SimpleGraph.IsIsolated.neighborSet_ne_singleton`: no vertex is its own only neighbour, and no
  vertex has an isolated vertex as its only neighbour.
* `SimpleGraph.incidenceSet_eq_image_neighborSet`: the edges at `u` are the pairs joining `u` to
  its neighbours, and `SimpleGraph.edgeSet_inter_incidenceSet_of_le` cuts them out of the edges at
  `u` of a supergraph.
* `SimpleGraph.support_eq_univ_iff_forall_not_isIsolated`: the support is the whole vertex type
  exactly when no vertex is isolated.
* `SimpleGraph.neighborTraces G A`: the subsets `{a ∈ A | G.Adj b a}` of a finite set `A`, for `b`
  a vertex of the whole graph, with `SimpleGraph.mem_neighborTraces` and the restriction law
  `SimpleGraph.image_inter_neighborTraces`.
* `SimpleGraph.coe_image_mk_subset_edgeSet` and `SimpleGraph.disjoint_coe_image_mk_edgeSet`: the
  pairs `s(u, x)` with `x ∈ X` are all edges, or none is one, exactly when `u` is adjacent to all,
  or to none, of the vertices of `X`.
-/

public section

open scoped symmDiff

namespace SimpleGraph

/-- On a graph with linearly ordered vertices, a labelling that increases along every edge, from
the smaller endpoint to the larger, keeps the order of the endpoints of every edge. -/
theorem lt_iff_lt_of_adj {V : Type*} [LinearOrder V] {H : SimpleGraph V} {α : Type*} [LT α]
    [Std.Asymm (α := α) (· < ·)] {f : V → α} (hf : ∀ i k, i < k → H.Adj i k → f i < f k)
    {i k : V} (h : H.Adj i k) : f i < f k ↔ i < k :=
  ⟨fun hik ↦ h.ne.lt_or_gt.resolve_right fun hki ↦ asymm (hf k i hki h.symm) hik,
    fun hik ↦ hf i k hik h⟩

variable {V : Type*}

/-- Edges of the complete graph correspond to two-element finite sets of vertices. -/
noncomputable def topEdgeSetEquivFinsetCardTwo (V : Type*) [DecidableEq V] :
    (⊤ : SimpleGraph V).edgeSet ≃ {t : Finset V // t.card = 2} :=
  Equiv.ofBijective (fun e ↦ ⟨e.val.toFinset,
    Sym2.card_toFinset_of_not_isDiag _ ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet
      e.property)⟩) (by
    constructor
    · intro e e' h
      apply Subtype.ext
      exact Sym2.ext fun a ↦ by
        rw [← Sym2.mem_toFinset, Subtype.mk.inj h, Sym2.mem_toFinset]
    · intro t
      obtain ⟨x, y, hxy, ht⟩ := Finset.card_eq_two.mp t.property
      exact ⟨⟨s(x, y), hxy⟩, Subtype.ext (by simp [ht, Sym2.toFinset_mk_eq])⟩)

@[simp]
theorem coe_topEdgeSetEquivFinsetCardTwo_apply [DecidableEq V]
    (e : (⊤ : SimpleGraph V).edgeSet) :
    (topEdgeSetEquivFinsetCardTwo V e : Finset V) = e.val.toFinset :=
  (rfl)

@[simp]
theorem topEdgeSetEquivFinsetCardTwo_apply_mk [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    topEdgeSetEquivFinsetCardTwo V ⟨s(x, y), hxy⟩ = ⟨{x, y}, Finset.card_pair hxy⟩ := by
  apply Subtype.ext
  simp [Sym2.toFinset_mk_eq]

@[simp]
theorem topEdgeSetEquivFinsetCardTwo_symm_apply_pair [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    (topEdgeSetEquivFinsetCardTwo V).symm ⟨{x, y}, Finset.card_pair hxy⟩ = ⟨s(x, y), hxy⟩ := by
  rw [Equiv.symm_apply_eq, topEdgeSetEquivFinsetCardTwo_apply_mk]

/-- Enlarging a binary relation can only add edges to its graph. -/
@[gcongr]
theorem fromRel_monotone : Monotone (fromRel (V := V)) := by
  intro r s h
  simp only [le_iff_adj, fromRel_adj]
  exact fun u v huv ↦ ⟨huv.1, huv.2.imp (h u v) (h v u)⟩

/-- For a symmetric relation, adjacent vertices are precisely distinct related vertices. -/
theorem _root_.Std.Symm.fromRel_adj {r : V → V → Prop} (sym : Std.Symm r) {u v : V} :
    (fromRel r).Adj u v ↔ r u v ∧ u ≠ v := by
  rw [SimpleGraph.fromRel_adj, or_iff_left_of_imp (sym.symm v u), and_comm]

-- Keep this rewrite explicit so simp can still apply edgeSet_fromEdgeSet and the order rules.
/-- The unordered pairs of a symmetric relation give the same graph as the relation itself. -/
theorem _root_.Std.Symm.fromEdgeSet_fromRel {r : V → V → Prop} (sym : Std.Symm r) :
    fromEdgeSet (Sym2.fromRel sym) = fromRel r := by
  ext
  rw [fromEdgeSet_adj, Sym2.fromRel_prop, sym.fromRel_adj]

/-- Two vertices are adjacent in the graph of a setoid exactly when distinct and related. -/
@[simp↓] theorem _root_.Setoid.fromRel_adj (r : Setoid V) {u v : V} :
    (fromRel r).Adj u v ↔ r u v ∧ u ≠ v :=
  r.iseqv.stdSymm.fromRel_adj

/-- The discrete partition gives the empty graph. -/
@[simp↓] theorem _root_.Setoid.fromRel_bot : fromRel (⊥ : Setoid V) = ⊥ := by
  ext
  simp

/-- The indiscrete partition gives the complete graph. -/
@[simp↓] theorem _root_.Setoid.fromRel_top : fromRel (⊤ : Setoid V) = ⊤ := by
  ext
  simp

/-- Constructing a simple graph via `SimpleGraph.fromRel` from its own adjacency relation recovers
the graph. -/
@[simp]
theorem fromRel_adj_self (G : SimpleGraph V) : fromRel G.Adj = G := by
  ext u v
  exact ⟨fun ⟨_, h⟩ => h.elim id (G.adj_comm v u).mp, fun h => ⟨G.ne_of_adj h, Or.inl h⟩⟩

/-- Recovering a simple graph from its `{1, t}` edge indicator (`t ≠ 1`) returns the original
graph. -/
theorem fromRel_ite_ne_one {M : Type*} [One M] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : M} (ht : t ≠ 1) :
    fromRel (fun u v => (if G.Adj u v then t else 1) ≠ 1) = G := by
  simp [ht]

/-- Two vertices are adjacent in `G₁ ∆ G₂` if and only if they are adjacent in exactly one of `G₁`
and `G₂`. -/
@[simp]
theorem symmDiff_adj (G₁ G₂ : SimpleGraph V) (u v : V) :
    (G₁ ∆ G₂).Adj u v ↔ Xor (G₁.Adj u v) (G₂.Adj u v) := by
  simp only [symmDiff_def, sup_adj, sdiff_adj, Xor]

/-- The edge set of `G₁ ∆ G₂` is the symmetric difference of their edge sets. -/
@[simp]
theorem edgeSet_symmDiff (G₁ G₂ : SimpleGraph V) :
    (G₁ ∆ G₂).edgeSet = G₁.edgeSet ∆ G₂.edgeSet := by
  simp only [symmDiff_def, edgeSet_sup, edgeSet_sdiff]

/-- No vertex is its own only neighbour. -/
@[simp]
theorem neighborSet_ne_singleton_self (G : SimpleGraph V) (v : V) : G.neighborSet v ≠ {v} :=
  fun h ↦ G.notMem_neighborSet_self (h ▸ Set.mem_singleton v)

/-- No vertex has an isolated vertex as its only neighbour. -/
theorem IsIsolated.neighborSet_ne_singleton {G : SimpleGraph V} {v : V} (h : G.IsIsolated v)
    (w : V) : G.neighborSet w ≠ {v} := fun hw ↦
  h w ((G.mem_neighborSet w v).1 (by rw [hw]; exact Set.mem_singleton v)).symm

/-- A graph has no isolated vertices exactly when its support is the whole vertex type. -/
theorem support_eq_univ_iff_forall_not_isIsolated {G : SimpleGraph V} :
    G.support = Set.univ ↔ ∀ v, ¬ G.IsIsolated v := by
  simp [Set.eq_univ_iff_forall, mem_support_iff_not_isIsolated]

/-! ### Incidence sets -/

/-- The edges at `u` are the pairs joining `u` to its neighbours. -/
theorem incidenceSet_eq_image_neighborSet (G : SimpleGraph V) (u : V) :
    G.incidenceSet u = Sym2.mkEmbedding u '' G.neighborSet u := by
  ext e
  constructor
  · rintro ⟨he, hue⟩
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hue
    exact ⟨x, (mem_neighborSet G u x).2 ((mem_edgeSet G).1 he), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (G.mem_incidenceSet u x).2 hx

/-- For a subgraph `G ≤ H`, the edges of `G` among the edges of `H` at `u` are the edges of `G` at
`u`. -/
theorem edgeSet_inter_incidenceSet_of_le {G H : SimpleGraph V} (h : G ≤ H) (u : V) :
    G.edgeSet ∩ H.incidenceSet u = G.incidenceSet u :=
  Set.ext fun _ => ⟨fun he => ⟨he.1, he.2.2⟩, fun he => ⟨he.1, edgeSet_mono h he.1, he.2⟩⟩

/-! ### Neighbourhood traces -/

section NeighborTraces

variable (G : SimpleGraph V)

open scoped Classical in
/-- The neighbourhood traces on a finite set `A`: the subsets of `A` of the form
`{a ∈ A | G.Adj b a}` for a vertex `b` of the whole graph. The family is finite for every vertex
type. -/
noncomputable def neighborTraces (A : Finset V) : Finset (Finset V) :=
  A.powerset.filter fun T ↦ ∃ b, (T : Set V) = (A : Set V) ∩ G.neighborSet b

variable {G}

/-- A finite set `T` is a neighbourhood trace on `A` exactly when, for some vertex `b`, the
members of `T` are the members of `A` adjacent to `b`. -/
@[simp]
theorem mem_neighborTraces {A T : Finset V} :
    T ∈ G.neighborTraces A ↔ ∃ b, ∀ a, a ∈ T ↔ a ∈ A ∧ G.Adj b a := by
  classical
  simp only [neighborTraces, Finset.mem_filter, Finset.mem_powerset, Set.ext_iff, Finset.mem_coe,
    Set.mem_inter_iff, mem_neighborSet]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨b, hb⟩ ↦ ⟨fun a ha ↦ ((hb a).1 ha).1, b, hb⟩⟩

/-- Each neighbourhood trace on `A` is a subset of `A`. -/
theorem subset_of_mem_neighborTraces {A T : Finset V} (hT : T ∈ G.neighborTraces A) : T ⊆ A := by
  obtain ⟨b, hb⟩ := mem_neighborTraces.1 hT
  exact fun a ha ↦ ((hb a).1 ha).1

/-- The trace `{a ∈ A | G.Adj b a}` of a vertex `b` is a neighbourhood trace on `A`. -/
theorem filter_adj_mem_neighborTraces [DecidableRel G.Adj] (A : Finset V) (b : V) :
    A.filter (G.Adj b ·) ∈ G.neighborTraces A :=
  mem_neighborTraces.2 ⟨b, fun _ ↦ Finset.mem_filter⟩

/-- For `s ⊆ A`, the neighbourhood traces on `s` are the intersections of `s` with the
neighbourhood traces on `A`. -/
theorem image_inter_neighborTraces [DecidableEq V] {A s : Finset V} (hs : s ⊆ A) :
    (G.neighborTraces A).image (s ∩ ·) = G.neighborTraces s := by
  classical
  ext T
  simp only [Finset.mem_image, mem_neighborTraces]
  have key : ∀ (b : V) (U : Finset V), (∀ a, a ∈ U ↔ a ∈ A ∧ G.Adj b a) →
      ∀ a, a ∈ s ∩ U ↔ a ∈ s ∧ G.Adj b a := fun b U hU a ↦ by
    rw [Finset.mem_inter, hU]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs h.1, h.2⟩⟩
  constructor
  · rintro ⟨U, ⟨b, hb⟩, rfl⟩
    exact ⟨b, key b U hb⟩
  · rintro ⟨b, hb⟩
    refine ⟨A.filter (G.Adj b ·), mem_neighborTraces.1 (filter_adj_mem_neighborTraces A b),
      Finset.ext fun a ↦ ?_⟩
    rw [key b _ (fun a ↦ Finset.mem_filter), hb]

end NeighborTraces

section Star

variable [DecidableEq V] {G : SimpleGraph V} {u : V} {X : Finset V}

/-- The pairs joining `u` to the vertices of `X` are all edges exactly when `u` is adjacent to
every vertex of `X`. -/
theorem coe_image_mk_subset_edgeSet :
    (X.image (s(u, ·)) : Set (Sym2 V)) ⊆ G.edgeSet ↔ ∀ x ∈ X, G.Adj u x := by
  simp [Set.subset_def]

/-- No pair joining `u` to a vertex of `X` is an edge exactly when `u` is adjacent to no vertex
of `X`. -/
theorem disjoint_coe_image_mk_edgeSet :
    Disjoint (X.image (s(u, ·)) : Set (Sym2 V)) G.edgeSet ↔ ∀ x ∈ X, ¬ G.Adj u x := by
  simp [Set.disjoint_left]

end Star

end SimpleGraph
