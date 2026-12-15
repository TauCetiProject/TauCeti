/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Trails
import TauCeti.Combinatorics.SimpleGraph.EvenDegree

/-!
# Euler's theorem

A finite simple graph on a nonempty vertex type has a closed walk traversing every edge exactly
once if and only if every degree is even and any two vertices that are not isolated are joined by
a walk. For two distinct vertices `u` and `v`, a walk from `u` to `v` traverses every edge exactly
once if and only if `u` and `v` are the vertices of odd degree and, again, any two vertices that
are not isolated are joined by a walk. Mathlib proves the necessity of the degree conditions
(`SimpleGraph.Walk.IsEulerian.even_degree_iff`); this file proves sufficiency.

Isolated vertices are allowed: they impose no condition, and the walk need not visit them. The
connectivity condition is stated for the vertices that are not isolated, so it is weaker than
connectedness of the graph.

The proof lengthens a trail as long as it misses an edge. Fix a trail from `u` to `v` such that,
in the graph of the edges it does not use, every degree is even. If an edge is unused, the
connectivity condition gives an unused edge at a vertex `x` of the trail, and by Veblen's theorem
this edge lies on a cycle of unused edges. Splicing the cycle into the trail at `x` gives a longer
trail with the same ends and the same property. For a closed walk the trail starts as the empty
walk at a vertex that is not isolated; for a walk from `u` to `v` it starts as a path from `u` to
`v`, whose deletion makes the degrees of `u` and `v` even.

## Main statements

* `SimpleGraph.isEulerian_iff_forall_even_degree_and_reachable`: **Euler's theorem**. On a
  nonempty finite vertex type, a simple graph is Eulerian if and only if every degree is even and
  any two vertices that are not isolated are joined by a walk.
* `SimpleGraph.Connected.isEulerian_iff_forall_even_degree`: a finite connected simple graph is
  Eulerian if and only if every degree is even.
* `SimpleGraph.Walk.IsEulerian.reachable_of_not_isIsolated`: if a walk traverses every edge, any
  two vertices that are not isolated are joined by a walk.
* `SimpleGraph.exists_isEulerian_trail_iff`: for distinct `u` and `v`, some walk from `u` to `v`
  traverses every edge exactly once if and only if the vertices of odd degree are exactly `u` and
  `v` and any two vertices that are not isolated are joined by a walk.

## References

* Reinhard Diestel, *Graph Theory*, sixth edition, Springer, 2025, Theorem 1.8.1, p. 22.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A walk that starts at a vertex of `p` and uses an edge outside `p` leaves the vertices of `p`
along an edge outside `p`: some vertex of `p` has an edge of `G` at it that is not an edge
of `p`. -/
private theorem Walk.exists_adj_notMem_edges {u v : V} (p : G.Walk u v) {a b : V}
    (q : G.Walk a b) (ha : a ∈ p.support) (hq : ∃ e ∈ q.edges, e ∉ p.edges) :
    ∃ x ∈ p.support, ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges := by
  induction q with
  | nil => simp at hq
  | @cons a c b h q ih =>
    by_cases hac : s(a, c) ∈ p.edges
    · refine ih (p.snd_mem_support_of_mem_edges hac) ?_
      obtain ⟨e, he, hep⟩ := hq
      rcases List.mem_cons.mp (Walk.edges_cons h q ▸ he) with rfl | he
      · exact absurd hac hep
      · exact ⟨e, he, hep⟩
    · exact ⟨a, ha, c, h, hac⟩

/-- If a walk traverses every edge, any two vertices that are not isolated are joined by a
walk. -/
theorem Walk.IsEulerian.reachable_of_not_isIsolated [DecidableEq V] {u v : V}
    {p : G.Walk u v} (hp : p.IsEulerian) {x y : V} (hx : ¬G.IsIsolated x)
    (hy : ¬G.IsIsolated y) : G.Reachable x y :=
  Walk.reachable_of_mem_support (hp.mem_support_of_not_isIsolated hx)
    (hp.mem_support_of_not_isIsolated hy)

variable [Fintype V] [DecidableRel G.Adj]

/-- A trail from `u` to `v` that misses an edge can be lengthened, keeping its ends, provided the
vertices of odd degree are exactly `u` and `v` when they differ, and none when they agree, any two
vertices that are not isolated are joined by a walk, and `u` is not isolated. -/
private theorem Walk.IsTrail.exists_isTrail_length_lt [DecidableEq V] {u v : V}
    (hdeg : ∀ w, Even (G.degree w) ↔ (u ≠ v → w ≠ u ∧ w ≠ v))
    (hconn : ∀ x y, ¬G.IsIsolated x → ¬G.IsIsolated y → G.Reachable x y)
    (hu : ¬G.IsIsolated u) {p : G.Walk u v} (hp : p.IsTrail) (hnot : ¬p.IsEulerian) :
    ∃ p' : G.Walk u v, p'.IsTrail ∧ p.length < p'.length := by
  classical
  -- Some edge `ab` of `G` is not an edge of `p`.
  obtain ⟨e, he, hep⟩ : ∃ e ∈ G.edgeSet, e ∉ p.edges := by
    by_contra! h
    exact hnot (hp.isEulerian_of_forall_mem h)
  induction e using Sym2.ind with | _ a b => ?_
  rw [SimpleGraph.mem_edgeSet] at he
  -- A walk from `u` to `a` followed by `ab` gives an unused edge `xy` at a vertex `x` of `p`.
  obtain ⟨q⟩ := hconn u a hu ((exists_adj_iff_not_isIsolated).mp ⟨b, he⟩)
  obtain ⟨x, hx, y, hxy, hxyp⟩ := p.exists_adj_notMem_edges (q.concat he) p.start_mem_support
    ⟨s(a, b), by simp [Walk.edges_concat], hep⟩
  -- The unused edges form a graph `H` with even degrees, so `xy` lies on a cycle `c` of `H`.
  set H := G.deleteEdges p.edgeSet
  have hHxy : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, hxyp⟩
  have hHdeg (w : V) : Even (H.degree w) := (hp.even_degree_deleteEdges_iff w).mpr (hdeg w)
  obtain ⟨c, hc, -⟩ := exists_isCycle_mem_edges_of_forall_even_degree hHdeg hHxy
  -- Splice `c` into `p` at `x`.
  let c' : G.Walk x x := c.mapLe (G.deleteEdges_le _)
  refine ⟨(p.takeUntil x hx).append (c'.append (p.dropUntil x hx)), ?_, ?_⟩
  · have hdisj : c'.edges.Disjoint p.edges := by
      refine List.disjoint_left.mpr fun e hec hep ↦ ?_
      have : e ∈ H.edgeSet := c.edges_subset_edgeSet (by rwa [Walk.edges_mapLe_eq_edges] at hec)
      exact ((edgeSet_deleteEdges _ ▸ this : e ∈ G.edgeSet \ p.edgeSet)).2 hep
    rw [Walk.isTrail_def] at hp ⊢
    have hp' := hp
    rw [← p.take_spec hx, Walk.edges_append] at hp' hdisj
    rw [Walk.edges_append, Walk.edges_append]
    have hc' : c'.edges.Nodup := (hc.isTrail.mapLe _).edges_nodup
    refine (List.perm_append_comm_assoc _ _ _).nodup_iff.mpr ?_
    exact List.nodup_append.mpr ⟨hc', hp', fun e he e' he' h ↦
      List.disjoint_left.mp hdisj he (h ▸ he')⟩
  · have hlen := congrArg Walk.length (p.take_spec hx)
    have := hc.three_le_length
    simp only [Walk.length_append, c', Walk.length_mapLe] at hlen ⊢
    omega

/-- A trail from `u` to `v` extends to an Eulerian walk from `u` to `v`, provided the vertices of
odd degree are exactly `u` and `v` when they differ, and none when they agree, any two vertices
that are not isolated are joined by a walk, and `u` is not isolated. -/
private theorem Walk.IsTrail.exists_isEulerian [DecidableEq V] {u v : V}
    (hdeg : ∀ w, Even (G.degree w) ↔ (u ≠ v → w ≠ u ∧ w ≠ v))
    (hconn : ∀ x y, ¬G.IsIsolated x → ¬G.IsIsolated y → G.Reachable x y)
    (hu : ¬G.IsIsolated u) {p : G.Walk u v} (hp : p.IsTrail) :
    ∃ p' : G.Walk u v, p'.IsEulerian := by
  classical
  induction hn : G.edgeFinset.card - p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  by_cases hE : p.IsEulerian
  · exact ⟨p, hE⟩
  obtain ⟨p', hp', hlt⟩ := hp.exists_isTrail_length_lt hdeg hconn hu hE
  have := hp'.length_le_card_edgeFinset
  exact ih _ (by omega) hp' rfl

/-- **Euler's theorem.** On a nonempty finite vertex type, a simple graph has a closed walk
traversing every edge exactly once if and only if every degree is even and any two vertices that
are not isolated are joined by a walk. -/
theorem isEulerian_iff_forall_even_degree_and_reachable [Nonempty V] :
    G.IsEulerian ↔ (∀ v, Even (G.degree v)) ∧
      ∀ x y, ¬G.IsIsolated x → ¬G.IsIsolated y → G.Reachable x y := by
  classical
  refine ⟨fun h ↦ ⟨h.even_degree, fun x y hx hy ↦
    h.elim fun hp ↦ hp.reachable_of_not_isIsolated hx hy⟩, fun ⟨hdeg, hconn⟩ ↦ ?_⟩
  by_cases hG : G = ⊥
  · subst hG
    exact IsEulerian.bot V
  -- Start from the empty walk at a vertex `u` that is not isolated.
  obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hG
  induction e using Sym2.ind with | _ u w => ?_
  have hu : ¬G.IsIsolated u := (exists_adj_iff_not_isIsolated).mp ⟨w, he⟩
  obtain ⟨p, hp⟩ := (Walk.IsTrail.nil (u := u)).exists_isEulerian (by simpa using hdeg) hconn hu
  exact IsEulerian.mk' ⟨u, p, hp⟩

/-- **Euler's theorem** for connected graphs. A finite connected simple graph has a closed walk
traversing every edge exactly once if and only if every degree is even. -/
theorem Connected.isEulerian_iff_forall_even_degree (hG : G.Connected) :
    G.IsEulerian ↔ ∀ v, Even (G.degree v) := by
  have := hG.nonempty
  rw [isEulerian_iff_forall_even_degree_and_reachable]
  exact and_iff_left fun x y _ _ ↦ hG x y

/-- **Euler's theorem** for trails. For distinct vertices `u` and `v` of a finite simple graph,
some walk from `u` to `v` traverses every edge exactly once if and only if the vertices of odd
degree are exactly `u` and `v` and any two vertices that are not isolated are joined by a walk. -/
theorem exists_isEulerian_trail_iff [DecidableEq V] {u v : V} (huv : u ≠ v) :
    (∃ p : G.Walk u v, p.IsEulerian) ↔ (∀ w, Odd (G.degree w) ↔ w = u ∨ w = v) ∧
      ∀ x y, ¬G.IsIsolated x → ¬G.IsIsolated y → G.Reachable x y := by
  -- The two degree conditions say the same thing.
  have hiff : (∀ w, Odd (G.degree w) ↔ w = u ∨ w = v) ↔
      ∀ w, Even (G.degree w) ↔ (u ≠ v → w ≠ u ∧ w ≠ v) := by
    refine forall_congr' fun w ↦ ?_
    rw [← Nat.not_even_iff_odd]
    simp only [ne_eq, huv, not_false_eq_true, forall_const]
    tauto
  rw [hiff]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨fun w ↦ hp.even_degree_iff, fun x y hx hy ↦
    hp.reachable_of_not_isIsolated hx hy⟩, fun ⟨hdeg, hconn⟩ ↦ ?_⟩
  -- An end of odd degree is not isolated.
  have hodd {w : V} (hw : ¬Even (G.degree w)) : ¬G.IsIsolated w := by
    rw [← G.notMem_support_iff_isIsolated, not_not, ← G.degree_pos_iff_mem_support]
    exact Nat.pos_of_ne_zero fun h ↦ hw (h ▸ Even.zero)
  have hu : ¬G.IsIsolated u := hodd fun h ↦ ((hdeg u).mp h huv).1 rfl
  have hv : ¬G.IsIsolated v := hodd fun h ↦ ((hdeg v).mp h huv).2 rfl
  -- Start from a path from `u` to `v`.
  obtain ⟨q⟩ := hconn u v hu hv
  exact (q.bypass_isPath.isTrail).exists_isEulerian hdeg hconn hu

end SimpleGraph
