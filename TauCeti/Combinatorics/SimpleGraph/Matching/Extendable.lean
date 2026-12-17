/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.TutteBerge
public import TauCeti.Combinatorics.SimpleGraph.Matching.VertexTransitive
public import TauCeti.Combinatorics.SimpleGraph.Transitive.EdgeConnectivity

/-!
# Every edge of a connected vertex-transitive graph lies in a maximum matching

Let `G` be a finite graph of even order with maximum degree `Δ` in which every nonempty proper
vertex set has at least `Δ` boundary edges. Then every edge `uv` of `G` lies in a perfect
matching. Delete the edges at `u` other than `uv`, getting a graph `H` in which every perfect
matching uses `uv`. If `H` had no perfect matching, Tutte's theorem would give a set `U` such that
`H − U` has more than `|U|` odd components, hence at least `|U| + 2` by parity. Each of them has at
least `Δ` boundary edges in `G`; such an edge either ends in `U`, and there are at most `Δ |U|` of
those, or is one of the at most `Δ - 1` deleted edges, each counted at most twice. This is a
special case of a theorem of Plesník.

By Mader's theorem (`SimpleGraph.IsVertexTransitive.degree_le_card_edgeBoundary`) a connected
vertex-transitive graph satisfies the boundary hypothesis, so for even order every edge lies in
a perfect matching. If instead some maximum matching misses a vertex, the graph is
factor-critical (`SimpleGraph.IsVertexTransitive.isFactorCriticalOn_univ`): for an edge `uv` some
maximum matching misses exactly `u`, and trading the edge at `v` for `uv`
(`SimpleGraph.Subgraph.IsMaximumMatching.exists_exchange`) gives a maximum matching through `uv`.

## Main results

* `SimpleGraph.exists_isPerfectMatching_adj_of_maxDegree_le_card_edgeBoundary`: in a finite graph
  of even order in which every nonempty proper vertex set has at least `Δ(G)` boundary pairs,
  every edge lies in a perfect matching.
* `SimpleGraph.IsVertexTransitive.exists_isPerfectMatching_adj`: in a finite connected
  vertex-transitive graph of even order, every edge lies in a perfect matching.
* `SimpleGraph.exists_maximum_matching_mem_edgeSet`: in a finite connected vertex-transitive graph,
  every edge lies in a maximum matching.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §3.5, Theorem 3.5.1.
* J. Plesník, *Connectivity of regular graphs and the existence of 1-factors*, Mat. Časopis Sloven.
  Akad. Vied 22 (1972), 310–318.
* L. Lovász and M. D. Plummer, *Matching Theory*, North-Holland, 1986, Theorem 3.4.2.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

section Counting

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Let `S i` be pairwise disjoint vertex sets such that every boundary pair of each `S i`
either ends in `U` or lies in `F`. Then their boundaries have at most `Δ(G) |U| + |F|` pairs in
total. -/
private lemma sum_card_edgeBoundary_le {ι : Type*} (O : Finset ι) (S : ι → Finset V)
    (hdisj : (O : Set ι).PairwiseDisjoint S) (U : Finset V) (F : Finset (V × V))
    (hF : ∀ i ∈ O, ∀ x y, x ∈ S i → y ∉ S i → G.Adj x y → y ∉ U → (x, y) ∈ F) :
    ∑ i ∈ O, #(G.edgeBoundary (S i)) ≤ G.maxDegree * #U + #F := by
  have hdisj' : (O : Set ι).PairwiseDisjoint fun i ↦ G.edgeBoundary (S i) :=
    fun i hi j hj hij ↦ (Finset.disjoint_left.2 fun p hpi hpj ↦
      Finset.disjoint_left.1 (hdisj hi hj hij) (mem_edgeBoundary.1 hpi).1
        (mem_edgeBoundary.1 hpj).1 : Disjoint (G.edgeBoundary (S i)) (G.edgeBoundary (S j)))
  -- The adjacent pairs ending in `U`, reversed, are the pairs inside `U` and those leaving `U`.
  have hU : #((G.interedges U U ∪ G.edgeBoundary U).image Prod.swap) ≤ G.maxDegree * #U := by
    refine card_image_le.trans ((card_union_le _ _).trans ?_)
    rw [← G.sum_degree_eq_card_interedges_add_card_edgeBoundary, mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ ↦ G.degree_le_maxDegree x
  rw [← card_biUnion hdisj']
  refine (card_le_card fun p hp ↦ ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right hU _))
  obtain ⟨i, hi, hp⟩ := mem_biUnion.1 hp
  obtain ⟨hx, hy, hxy⟩ := mem_edgeBoundary.1 hp
  by_cases hyU : p.2 ∈ U
  · refine mem_union_left _ (mem_image.2 ⟨p.swap, ?_, p.swap_swap⟩)
    by_cases hxU : p.1 ∈ U
    · exact mem_union_left _ ((G.mem_interedges_iff).2 ⟨hyU, hxU, hxy.symm⟩)
    · exact mem_union_right _ (mem_edgeBoundary.2 ⟨hyU, hxU, hxy.symm⟩)
  · exact mem_union_right _ (hF i hi _ _ hx hy hxy hyU)

end Counting

/-- The vertex sets of the odd components of `H − U`: there are `H.numOddComponents U` of them,
they are nonempty and pairwise disjoint, and every edge of `H` leaving one of them ends in `U`. -/
private lemma exists_finset_oddComponents [Finite V] (H : SimpleGraph V) (U : Finset V) :
    ∃ O : Finset (Finset V), #O = H.numOddComponents U ∧ (O : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ S ∈ O, S.Nonempty ∧ ∀ x y, x ∈ S → y ∉ S → H.Adj x y → y ∈ U := by
  classical
  have := Fintype.ofFinite V
  set X := ((⊤ : H.Subgraph).deleteVerts (U : Set V)).coe
  have hverts (x : V) : x ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts ↔ x ∉ U := by simp
  let S : X.ConnectedComponent → Finset V :=
    fun c ↦ univ.filter fun x ↦ ∃ hx, X.connectedComponentMk ⟨x, hx⟩ = c
  have hmemS {c : X.ConnectedComponent} {x : V} :
      x ∈ S c ↔ ∃ hx, X.connectedComponentMk ⟨x, hx⟩ = c := by simp [S]
  have hne (c : X.ConnectedComponent) : (S c).Nonempty := by
    induction c using ConnectedComponent.ind with
    | h w => exact ⟨w, hmemS.2 ⟨w.property, rfl⟩⟩
  have hdisj (c c' : X.ConnectedComponent) (h : c ≠ c') : Disjoint (S c) (S c') :=
    Finset.disjoint_left.2 fun x hx hx' ↦ by
      obtain ⟨_, rfl⟩ := hmemS.1 hx
      obtain ⟨_, rfl⟩ := hmemS.1 hx'
      exact h rfl
  have hinj : Set.InjOn S (Set.toFinite X.oddComponents).toFinset := fun c _ c' _ h ↦
    by_contra fun hcc ↦ (hne c).ne_empty (disjoint_self.1 (h ▸ hdisj c c' hcc))
  refine ⟨(Set.toFinite X.oddComponents).toFinset.image S, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinj, numOddComponents_def,
      Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  · rintro _ hA _ hB hAB
    obtain ⟨c, -, rfl⟩ := mem_image.1 hA
    obtain ⟨c', -, rfl⟩ := mem_image.1 hB
    exact hdisj c c' fun h ↦ hAB (h ▸ rfl)
  · rintro _ hA
    obtain ⟨c, -, rfl⟩ := mem_image.1 hA
    refine ⟨hne c, fun x y hx hy hxy ↦ ?_⟩
    by_contra hyU
    obtain ⟨hx', rfl⟩ := hmemS.1 hx
    have hy' := (hverts y).2 hyU
    have hadj : X.Adj ⟨x, hx'⟩ ⟨y, hy'⟩ := by
      simpa [X, (hverts x).1 hx', hyU] using hxy
    exact hy (hmemS.2 ⟨hy', (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm⟩)

section Plesnik

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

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
  obtain ⟨O, hO, hOdisj, hOS⟩ := exists_finset_oddComponents H U
  rw [isTutteViolator_iff_ncard_lt_numOddComponents, ← hO, Set.ncard_coe_finset] at hU
  have hpar := H.even_card_add_ncard_add_numOddComponents (U : Set V)
  rw [← hO, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hpar
  -- By parity `H − U` has at least `|U| + 2` odd components.
  have hO2 : #U + 2 ≤ #O := by
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hpar
    omega
  have hproper (S : Finset V) (hS : S ∈ O) : S ≠ univ := fun h ↦ by
    obtain ⟨T, hT, hTS⟩ := exists_mem_ne (by omega : 1 < #O) S
    obtain ⟨x, hx⟩ := (hOS T hT).1
    exact Finset.disjoint_left.1 (hOdisj hT hS hTS) hx (eq_univ_iff_forall.1 h x)
  -- Each odd component has at least `Δ` boundary pairs in `G`, ending in `U` or lying in `F`.
  have hlow : #O • G.maxDegree ≤ ∑ S ∈ O, #(G.edgeBoundary S) :=
    card_nsmul_le_sum _ _ _ fun S hS ↦ hb S (hOS S hS).1 (hproper S hS)
  have hup := sum_card_edgeBoundary_le (G := G) O id hOdisj U F
    fun S hS x y hx hy hxy hyU ↦ hF x y hxy fun h ↦ hyU ((hOS S hS).2 x y hx hy h)
  have h1 := Nat.mul_le_mul_right G.maxDegree hO2
  simp only [smul_eq_mul, id] at hlow hup
  -- `(|U| + 2) Δ ≤ Δ |U| + |F|` contradicts `|F| < 2 Δ`.
  rw [Nat.add_mul, Nat.mul_comm #U] at h1
  omega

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
  -- The deleted edges, as ordered pairs: fewer than `2 Δ(G)` of them.
  set N := (G.neighborFinset u).erase v
  have hF : #(N.image (Prod.mk u) ∪ N.image fun w ↦ (w, u)) < 2 * G.maxDegree := by
    refine (card_union_le _ _).trans_lt ?_
    have := card_image_le (s := N) (f := Prod.mk u)
    have := card_image_le (s := N) (f := fun w ↦ (w, u))
    have := G.degree_le_maxDegree u
    rw [card_erase_of_mem (by simpa using huv), card_neighborFinset_eq_degree] at *
    have := G.degree_pos_iff_exists_adj u |>.2 ⟨v, huv⟩
    omega
  obtain ⟨M, hM⟩ : ∃ M : H.Subgraph, M.IsPerfectMatching := by
    refine tutte.2 (not_isTutteViolator_of_maxDegree_le_card_edgeBoundary hb heven _ hF ?_)
    intro x y hxy hn
    simp only [hH, deleteEdges_adj, hxy, true_and, not_not, Set.mem_sdiff,
      Set.mem_singleton_iff, Sym2.eq_iff, incidenceSet, Set.mem_ofPred_eq, Sym2.mem_iff] at hn
    rcases hn with ⟨⟨-, rfl | rfl⟩, hne⟩
    · exact mem_union_left _ (mem_image.2 ⟨y, by simp_all [N], rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨x, by simp_all [N, hxy.symm], rfl⟩)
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

end Plesnik

/-- In a finite preconnected (for instance connected) vertex-transitive graph of even order,
every edge `uv` lies in a perfect matching. -/
theorem IsVertexTransitive.exists_isPerfectMatching_adj [Finite V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (hG : G.Preconnected) (heven : Even (Nat.card V)) {u v : V}
    (huv : G.Adj u v) : ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at heven
  refine exists_isPerfectMatching_adj_of_maxDegree_le_card_edgeBoundary
    (fun S hS hS' ↦ ?_) heven huv
  have : Nonempty V := ⟨u⟩
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  rw [hw]
  exact hvt.degree_le_card_edgeBoundary hG hS hS' w

/-- **Every edge lies in a maximum matching** (Godsil–Royle, Theorem 3.5.1). In a finite
connected vertex-transitive graph, every edge `e` lies in a matching with the largest number of
edges. -/
theorem exists_maximum_matching_mem_edgeSet [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hvt : IsVertexTransitive G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ M : G.Subgraph, M.IsMatching ∧ e ∈ M.edgeSet ∧
      ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard := by
  induction e using Sym2.ind with
  | _ u v => ?_
  rw [mem_edgeSet] at he
  suffices ∃ M : G.Subgraph, M.IsMaximumMatching ∧ M.Adj u v by
    obtain ⟨M, hM, huv⟩ := this
    exact ⟨M, hM.isMatching, huv, fun M' hM' ↦ hM.le_ncard_edgeSet hM' (Set.toFinite _)⟩
  obtain ⟨N, hN⟩ := G.exists_isMaximumMatching matchingNum_ne_top_of_finite
  by_cases hmiss : ∃ w, w ∉ N.verts
  · -- `G` is factor-critical: some maximum matching misses exactly `u`; trade its edge at `v`.
    obtain ⟨w, hw⟩ := hmiss
    obtain ⟨N', hN', hN'v⟩ :=
      (hvt.isFactorCriticalOn_univ hG hN hw).exists_isMatching (Set.mem_univ u)
    have hN'max : N'.IsMaximumMatching := by
      refine hN'.isMaximumMatching_of_ncard_verts_le hN (Set.toFinite _) ?_
      rw [hN'v, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ u),
        ← Set.ncard_sdiff_singleton_of_mem (Set.mem_univ w)]
      exact Set.ncard_le_ncard fun x hx ↦ ⟨Set.mem_univ x, fun h ↦ hw (h ▸ hx)⟩
    have hu : u ∉ N'.verts := by simp [hN'v]
    obtain ⟨z, hz, -⟩ := hN' (by simp [hN'v, he.ne.symm] : v ∈ N'.verts)
    obtain ⟨M, hM, -, hMe⟩ := hN'max.exists_exchange hu he hz
    refine ⟨M, hM, ?_⟩
    rw [← Subgraph.mem_edgeSet, hMe, Set.mem_symmDiff]
    exact .inr ⟨by simp, fun h ↦ hu (Subgraph.mem_edgeSet.1 h).fst_mem⟩
  · -- Every maximum matching is perfect, so the order is even.
    push Not at hmiss
    have := Fintype.ofFinite V
    have heven : Even (Nat.card V) := by
      rw [Nat.card_eq_fintype_card]
      exact (Subgraph.IsPerfectMatching.even_card ⟨hN.isMatching, hmiss⟩ :)
    obtain ⟨M, hM, huv⟩ := hvt.exists_isPerfectMatching_adj hG.preconnected heven he
    exact ⟨M, hM.isMaximumMatching, huv⟩

end SimpleGraph
