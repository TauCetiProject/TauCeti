/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric
public import TauCeti.Combinatorics.SimpleGraph.Matching.TutteBerge

/-!
# Every edge lies in a perfect matching when all edge boundaries are large

Let `G` be a finite graph of even order with maximum degree `Δ` in which every nonempty proper
vertex set has at least `Δ` boundary edges. Then every edge `uv` of `G` lies in a perfect
matching. Delete the edges at `u` other than `uv`, getting a graph `H` in which every perfect
matching uses `uv`. If `H` had no perfect matching, Tutte's theorem would give a set `U` such that
`H − U` has more than `|U|` odd components, hence at least `|U| + 2` by parity. Each of them has at
least `Δ` boundary edges in `G`; such an edge either ends in `U`, and there are at most `Δ |U|` of
those, or is one of the at most `Δ - 1` deleted edges, each counted at most twice. This is a
special case of a theorem of Plesník.

## Main results

* `SimpleGraph.exists_isPerfectMatching_deleteEdges_of_maxDegree_le_card_edgeBoundary`:
  under the same hypotheses, deleting fewer than `Δ(G)` edges leaves a perfect matching.
* `SimpleGraph.exists_isPerfectMatching_adj_of_maxDegree_le_card_edgeBoundary`: in a finite graph
  of even order in which every nonempty proper vertex set has at least `Δ(G)` boundary pairs,
  every edge lies in a perfect matching.

## References

* J. Plesník, *Connectivity of regular graphs and the existence of 1-factors*, Mat. Časopis Sloven.
  Akad. Vied 22 (1972), 310–318.
* L. Lovász and M. D. Plummer, *Matching Theory*, North-Holland, 1986, Theorem 3.4.2.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Let `G` have even order, with every nonempty proper vertex set having at least `Δ(G)` boundary
pairs. If the adjacent pairs of `G` that are not adjacent in `H` lie in a set `F` of fewer than
`2 Δ(G)` pairs, then `H` satisfies Tutte's condition. -/
private lemma not_isTutteViolator_of_maxDegree_le_card_edgeBoundary
    (hb : ∀ S : Finset V, S.Nonempty → S ≠ univ → G.maxDegree ≤ #(G.edgeBoundary S))
    (heven : Even (Fintype.card V)) {H : SimpleGraph V} (F : Finset (V × V))
    (hFcard : #F < 2 * G.maxDegree) (hF : ∀ x y, G.Adj x y → ¬H.Adj x y → (x, y) ∈ F)
    (U' : Set V) : ¬H.IsTutteViolator U' := by
  intro hU
  obtain ⟨U, rfl⟩ := (Set.toFinite U').exists_finset_coe
  obtain ⟨O, hO, hOdisj, hOS⟩ := H.exists_finset_oddComponents (U : Set V)
  rw [isTutteViolator_iff_ncard_lt_numOddComponents, ← hO, Set.ncard_coe_finset] at hU
  have hpar := H.even_card_add_ncard_add_numOddComponents (U : Set V)
  rw [← hO, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hpar
  -- By parity `H − U` has at least `|U| + 2` odd components.
  have hO2 : #U + 2 ≤ #O := by
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hpar
    omega
  have hne (S : Finset V) (hS : S ∈ O) : S.Nonempty := card_pos.1 (hOS S hS).1.pos
  have hproper (S : Finset V) (hS : S ∈ O) : S ≠ univ := fun h ↦ by
    obtain ⟨T, hT, hTS⟩ := exists_mem_ne (by omega : 1 < #O) S
    obtain ⟨x, hx⟩ := hne T hT
    exact Finset.disjoint_left.1 (hOdisj hT hS hTS) hx (eq_univ_iff_forall.1 h x)
  -- Each odd component has at least `Δ` boundary pairs in `G`, ending in `U` or lying in `F`.
  have hlow : #O • G.maxDegree ≤ ∑ S ∈ O, #(G.edgeBoundary S) :=
    card_nsmul_le_sum _ _ _ fun S hS ↦ hb S (hne S hS) (hproper S hS)
  have hup := sum_card_edgeBoundary_le (G := G) O id hOdisj U F
    fun S hS x y hx hy hxy hyU ↦ hF x y hxy fun h ↦ hyU ((hOS S hS).2 x y hx hy h)
  have h1 := Nat.mul_le_mul_right G.maxDegree hO2
  simp only [smul_eq_mul, id] at hlow hup
  -- `(|U| + 2) Δ ≤ Δ |U| + |F|` contradicts `|F| < 2 Δ`.
  rw [Nat.add_mul, Nat.mul_comm #U] at h1
  omega

/-- **Plesník's theorem**, in the form used here: in a finite graph of even order in which every
nonempty proper vertex set has at least `Δ(G)` boundary pairs, deleting fewer than `Δ(G)` edges
leaves a perfect matching. -/
theorem exists_isPerfectMatching_deleteEdges_of_maxDegree_le_card_edgeBoundary
    (hb : ∀ S : Finset V, S.Nonempty → S ≠ univ → G.maxDegree ≤ #(G.edgeBoundary S))
    (heven : Even (Fintype.card V)) {F : Set (Sym2 V)} (hF : F.ncard < G.maxDegree) :
    ∃ M : (G.deleteEdges F).Subgraph, M.IsPerfectMatching := by
  classical
  set P := (univ : Finset (V × V)).filter fun q ↦ G.Adj q.1 q.2 ∧ s(q.1, q.2) ∈ F with hP
  -- Each deleted edge gives two ordered pairs in `K := G ⊓ fromEdgeSet F`, so `#P < 2 Δ(G)`.
  set K : SimpleGraph V := G ⊓ SimpleGraph.fromEdgeSet F
  have hPcard : #P < 2 * G.maxDegree := by
    have hPeq : #P = ∑ u : V, K.degree u := by
      simp_rw [← card_neighborFinset_eq_degree]
      rw [hP, ← card_sigma]
      refine card_bij (fun q _ ↦ ⟨q.1, q.2⟩) (fun q hq ↦ ?_) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simpa using h)
        fun ⟨u, v⟩ huv ↦ ?_
      · simp only [mem_filter, mem_univ, true_and] at hq
        simp only [mem_sigma, mem_univ, true_and, mem_neighborFinset, K, inf_adj, fromEdgeSet_adj]
        exact ⟨hq.1, hq.2, hq.1.ne⟩
      · simp only [mem_sigma, mem_univ, true_and, mem_neighborFinset, K, inf_adj,
          fromEdgeSet_adj] at huv
        exact ⟨(u, v), mem_filter.2 ⟨mem_univ _, huv.1, huv.2.1⟩, rfl⟩
    have hKe : K.edgeSet ⊆ F := fun e he ↦ by
      rw [edgeSet_inf, edgeSet_fromEdgeSet] at he
      exact he.2.1
    have hKcard : #K.edgeFinset ≤ F.ncard := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
      exact Set.ncard_le_ncard hKe (Set.toFinite F)
    rw [hPeq, K.sum_degrees_eq_twice_card_edges]
    omega
  refine tutte.2 (not_isTutteViolator_of_maxDegree_le_card_edgeBoundary hb heven P hPcard ?_)
  intro x y hxy hn
  rw [deleteEdges_adj, not_and_or, not_not] at hn
  exact mem_filter.2 ⟨mem_univ _, hxy, hn.resolve_left (not_not.2 hxy)⟩

/-- **Every edge lies in a perfect matching** (a special case of Plesník's theorem). In a finite
graph of even order in which every nonempty proper vertex set has at least `Δ(G)` boundary pairs,
every edge `uv` lies in a perfect matching. -/
theorem exists_isPerfectMatching_adj_of_maxDegree_le_card_edgeBoundary
    (hb : ∀ S : Finset V, S.Nonempty → S ≠ univ → G.maxDegree ≤ #(G.edgeBoundary S))
    (heven : Even (Fintype.card V)) {u v : V} (huv : G.Adj u v) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v := by
  classical
  -- `H` is `G` without the edges at `u` other than `uv`.
  set H := G.deleteEdges (G.incidenceSet u \ {s(u, v)}) with hH
  have hHG : H ≤ G := deleteEdges_le _
  -- Fewer than `Δ(G)` edges are deleted: the edges at `u` other than `uv`.
  have hF : (G.incidenceSet u \ {s(u, v)}).ncard < G.maxDegree := by
    rw [Set.ncard_sdiff_singleton_of_mem ((G.mem_incidenceSet u v).2 huv), ncard_incidenceSet]
    have := G.degree_le_maxDegree u
    have := G.degree_pos_iff_exists_adj u |>.2 ⟨v, huv⟩
    omega
  obtain ⟨M, hM⟩ : ∃ M : H.Subgraph, M.IsPerfectMatching :=
    exists_isPerfectMatching_deleteEdges_of_maxDegree_le_card_edgeBoundary hb heven hF
  -- A perfect matching of `H` matches `u` to `v`, and is a perfect matching of `G`.
  obtain ⟨w, hw, -⟩ := hM.1 (hM.2 u)
  obtain rfl : w = v := by
    by_contra hwv
    have huw := M.adj_sub hw
    refine (deleteEdges_adj.1 huw).2 ⟨(G.mem_incidenceSet u w).2 (hHG huw), ?_⟩
    simp [hwv, huv.ne]
  refine ⟨M.map (Hom.ofLE hHG), ⟨hM.1.map_ofLE hHG, fun x ↦ ?_⟩, ?_⟩
  · simpa using hM.2 x
  · rw [Subgraph.map_adj]
    exact ⟨u, w, hw, rfl, rfl⟩

end SimpleGraph
