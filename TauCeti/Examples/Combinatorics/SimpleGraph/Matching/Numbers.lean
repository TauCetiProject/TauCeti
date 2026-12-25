/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
public import TauCeti.Combinatorics.SimpleGraph.Matching.EdgeCover.Basic

/-!
# Matching, edge cover, independence and vertex cover numbers of small graphs

This file computes the four numbers `ν(G) = G.matchingNum`, `ρ(G) = G.edgeCoverNum`,
`α(G) = G.indepNum` and `τ(G) = G.vertexCoverNum` for the standard families of graphs, and checks
Gallai's identities `ν + ρ = n` and `α + τ = n` and Kőnig's edge cover theorem `α = ρ` on them.

* **Paths.** The path `P_n` on `n` vertices has `ν = τ = ⌊n / 2⌋` and `α = ⌈n / 2⌉`
  (`matchingNum_pathGraph`, `vertexCoverNum_pathGraph`, `indepNum_pathGraph`), and `ρ = ⌈n / 2⌉`
  unless `n = 1` (`edgeCoverNum_pathGraph`).
* **Cycles.** The cycle `C_n` has `ν = ⌊n / 2⌋` (`matchingNum_cycleGraph`) and, unless `n = 1`,
  `α = ⌊n / 2⌋` and `τ = ρ = ⌈n / 2⌉` (`indepNum_cycleGraph`, `vertexCoverNum_cycleGraph`,
  `edgeCoverNum_cycleGraph`). The upper bound on `α` holds because the rotation of the cycle moves
  an independent set off itself. For odd `n` the cycle has `τ = ν + 1`: unlike the bipartite
  case, the inequality `ν ≤ τ` is strict.
* **Stars.** A star on a vertex type with at least two elements has `ν = τ = 1`
  (`matchingNum_starGraph`, `vertexCoverNum_starGraph`), and on `n ≥ 2` vertices `α = ρ = n - 1`
  (`indepNum_starGraph`, `edgeCoverNum_starGraph`).
* **Complete bipartite graphs.** `K_(a,b)` has `ν = τ = min a b`
  (`matchingNum_completeBipartiteGraph`, `vertexCoverNum_completeBipartiteGraph`), and
  `ρ = max a b = α` when both sides are nonempty (`edgeCoverNum_completeBipartiteGraph`); the
  independence number is `SimpleGraph.indepNum_completeBipartiteGraph`.
* **The Petersen graph.** `ν = ρ = 5` and `τ = 6` (`matchingNum_petersenGraph`,
  `edgeCoverNum_petersenGraph`, `vertexCoverNum_petersenGraph`); `α = 4` is
  `TauCeti.indepNum_petersenGraph`.
* **Degenerate cases.** On the empty vertex type all four numbers are `0`. The graph on three
  vertices with one edge and one isolated vertex has `ν = τ = 1`, `α = 2` and `ρ = ⊤`, so the
  hypothesis of Gallai's identity `SimpleGraph.matchingNum_add_edgeCoverNum` that every vertex has
  a neighbour cannot be dropped.
* **Kőnig's edge cover theorem.** `α = ρ = 3` for `K_(1,3)`, the `6`-cycle and `K_(2,3)`, while
  the triangle, which is not bipartite, has `α = 1` and `ρ = 2`.
* **Maximal and maximum matchings differ.** In the path `a b c d`, the middle edge `bc` is a
  maximal matching, as no edge can be added to it, but the matching number is `2`.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI/UvA, version of
  March 23, 2017: §3.1, Theorem 3.1, p. 39 (Gallai's identities), Corollary 3.3a, p. 42 (Kőnig's
  edge cover theorem).
-/

public section

open SimpleGraph Set Function

namespace TauCeti.Examples.MatchingNumber

/-! ### Paths -/

/-- The path on `n` vertices has matching number `⌊n / 2⌋`. -/
theorem matchingNum_pathGraph (n : ℕ) : (pathGraph n).matchingNum = (n / 2 : ℕ) := by
  refine le_antisymm (by simpa using (pathGraph n).matchingNum_le_natCard_div_two) ?_
  have h := enatCard_le_matchingNum (G := pathGraph n) (ι := Fin (n / 2))
    (a := fun i ↦ ⟨2 * i, by omega⟩) (b := fun i ↦ ⟨2 * i + 1, by omega⟩)
    (by rintro (i | i) (j | j) h <;> simp [Fin.ext_iff] at h ⊢ <;> omega)
    (fun i ↦ by simp [pathGraph_adj])
  simpa using h

/-- The path on `n` vertices has vertex cover number `⌊n / 2⌋`. -/
theorem vertexCoverNum_pathGraph (n : ℕ) : (pathGraph n).vertexCoverNum = (n / 2 : ℕ) := by
  refine le_antisymm ?_ ((matchingNum_pathGraph n).symm.le.trans (matchingNum_le_vertexCoverNum _))
  let c : Fin (n / 2) → Fin n := fun i ↦ ⟨2 * i + 1, by omega⟩
  have hc : Injective c := fun i j h ↦ by simpa [c, Fin.ext_iff] using h
  have hcover : (pathGraph n).IsVertexCover (range c) := by
    intro u v huv
    rw [pathGraph_adj] at huv
    rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu
    · exact .inr ⟨⟨v / 2, by omega⟩, Fin.ext (by simp [c]; omega)⟩
    · exact .inl ⟨⟨u / 2, by omega⟩, Fin.ext (by simp [c]; omega)⟩
  simpa [hc.encard_range] using hcover.vertexCoverNum_le

/-- The path on `n` vertices has independence number `⌈n / 2⌉`. -/
theorem indepNum_pathGraph (n : ℕ) : (pathGraph n).indepNum = (n + 1) / 2 := by
  have h := (pathGraph n).indepNum_add_vertexCoverNum_eq_enatCard
  rw [vertexCoverNum_pathGraph, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  norm_cast at h
  omega

/-- The path on `n ≠ 1` vertices has edge cover number `⌈n / 2⌉`. -/
theorem edgeCoverNum_pathGraph {n : ℕ} (hn : n ≠ 1) :
    (pathGraph n).edgeCoverNum = ((n + 1) / 2 : ℕ) := by
  have h := (pathGraph n).matchingNum_add_edgeCoverNum fun v ↦ by
    by_cases hv : v.val + 1 < n
    · exact ⟨⟨v + 1, hv⟩, by simp [pathGraph_adj]⟩
    · exact ⟨⟨v - 1, by omega⟩, by simp [pathGraph_adj]; omega⟩
  rw [matchingNum_pathGraph, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  rw [(ENat.addLECancellable_natCast _).eq_tsub_of_add_eq ((add_comm _ _).trans h),
    ← ENat.natCast_sub]
  congr 1
  omega

/-! ### Cycles -/

/-- The cycle on `n` vertices has matching number `⌊n / 2⌋`. -/
theorem matchingNum_cycleGraph (n : ℕ) : (cycleGraph n).matchingNum = (n / 2 : ℕ) :=
  le_antisymm (by simpa using (cycleGraph n).matchingNum_le_natCard_div_two)
    ((matchingNum_pathGraph n).symm.le.trans (matchingNum_mono pathGraph_le_cycleGraph))

/-- The cycle on `n ≠ 1` vertices has independence number `⌊n / 2⌋`. -/
theorem indepNum_cycleGraph {n : ℕ} (hn : n ≠ 1) : (cycleGraph n).indepNum = n / 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (cycleGraph n).exists_isNIndepSet_indepNum
    have hdisj : Disjoint s (s.map (finRotate n).toEmbedding) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv'
      have hadj := cycleGraph_adj_finRotate hn w
      exact hs.isIndepSet hw hv hadj.ne hadj
    have hcard := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_univ _)
    rw [Finset.card_map, Fintype.card_fin, hs.card_eq] at hcard
    omega
  · let f : Fin (n / 2) ↪ Fin n := ⟨fun i ↦ ⟨2 * i, by omega⟩, fun i j h ↦ by
      simpa [Fin.ext_iff] using h⟩
    have hind : (cycleGraph n).IsIndepSet (Finset.univ.map f : Finset (Fin n)) := by
      intro u hu v hv _ huv
      simp only [Finset.coe_map, Finset.coe_univ, image_univ, mem_range] at hu hv
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      have hi : (f i : ℕ) = 2 * i := rfl
      have hj : (f j : ℕ) = 2 * j := rfl
      rw [cycleGraph_adj_iff_val hn, hi, hj] at huv
      omega
    simpa using hind.card_le_indepNum

/-- The cycle on `n ≠ 1` vertices has vertex cover number `⌈n / 2⌉`. -/
theorem vertexCoverNum_cycleGraph {n : ℕ} (hn : n ≠ 1) :
    (cycleGraph n).vertexCoverNum = ((n + 1) / 2 : ℕ) := by
  have h := (cycleGraph n).indepNum_add_vertexCoverNum_eq_enatCard
  rw [indepNum_cycleGraph hn, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  rw [(ENat.addLECancellable_natCast _).eq_tsub_of_add_eq ((add_comm _ _).trans h),
    ← ENat.natCast_sub]
  congr 1
  omega

/-- The cycle on `n ≠ 1` vertices has edge cover number `⌈n / 2⌉`. -/
theorem edgeCoverNum_cycleGraph {n : ℕ} (hn : n ≠ 1) :
    (cycleGraph n).edgeCoverNum = ((n + 1) / 2 : ℕ) := by
  have h := (cycleGraph n).matchingNum_add_edgeCoverNum fun v ↦
    ⟨_, cycleGraph_adj_finRotate hn v⟩
  rw [matchingNum_cycleGraph, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  rw [(ENat.addLECancellable_natCast _).eq_tsub_of_add_eq ((add_comm _ _).trans h),
    ← ENat.natCast_sub]
  congr 1
  omega

/-! ### Stars -/

section Star

variable {V : Type*} (r : V)

/-- The centre `r` covers every edge of the star. -/
private theorem vertexCoverNum_starGraph_le_one : (starGraph r).vertexCoverNum ≤ 1 := by
  have hcover : (starGraph r).IsVertexCover {r} := fun x y hxy ↦ by
    simpa using (starGraph_adj.1 hxy).2
  simpa using hcover.vertexCoverNum_le

/-- A star with a second vertex has an edge. -/
private theorem one_le_matchingNum_starGraph [Nontrivial V] : 1 ≤ (starGraph r).matchingNum := by
  obtain ⟨v, hv⟩ := exists_ne r
  exact one_le_matchingNum_iff.2 (ne_bot_iff_exists_adj.2 ⟨_, _, starGraph_center_adj hv.symm⟩)

/-- A star on at least two vertices has matching number `1`. -/
theorem matchingNum_starGraph [Nontrivial V] : (starGraph r).matchingNum = 1 :=
  le_antisymm ((matchingNum_le_vertexCoverNum _).trans (vertexCoverNum_starGraph_le_one r))
    (one_le_matchingNum_starGraph r)

/-- A star on at least two vertices has vertex cover number `1`. -/
theorem vertexCoverNum_starGraph [Nontrivial V] : (starGraph r).vertexCoverNum = 1 :=
  le_antisymm (vertexCoverNum_starGraph_le_one r)
    ((one_le_matchingNum_starGraph r).trans (matchingNum_le_vertexCoverNum _))

variable [Finite V]

/-- The star on `n ≥ 2` vertices has independence number `n - 1`. -/
theorem indepNum_starGraph [Nontrivial V] : (starGraph r).indepNum = Nat.card V - 1 := by
  have h := (starGraph r).indepNum_add_vertexCoverNum_eq_enatCard
  rw [vertexCoverNum_starGraph, ENat.card_eq_coe_natCard] at h
  norm_cast at h
  omega

/-- The star on `n ≥ 2` vertices has edge cover number `n - 1`. -/
theorem edgeCoverNum_starGraph [Nontrivial V] :
    (starGraph r).edgeCoverNum = (Nat.card V - 1 : ℕ) := by
  have h := (starGraph r).matchingNum_add_edgeCoverNum fun v ↦ by
    by_cases hv : v = r
    · obtain ⟨w, hw⟩ := exists_ne r
      subst hv
      exact ⟨w, starGraph_center_adj hw.symm⟩
    · exact ⟨r, starGraph_center_adj' (Ne.symm hv)⟩
  rw [matchingNum_starGraph, ENat.card_eq_coe_natCard, ← Nat.cast_one] at h
  rw [(ENat.addLECancellable_natCast _).eq_tsub_of_add_eq ((add_comm _ _).trans h),
    ← ENat.natCast_sub]

end Star

/-! ### Complete bipartite graphs -/

section CompleteBipartite

variable (V W : Type*) [Fintype V] [Fintype W]

/-- `K_(a,b)` has vertex cover number `min a b`. -/
theorem vertexCoverNum_completeBipartiteGraph :
    (completeBipartiteGraph V W).vertexCoverNum = (min (Fintype.card V) (Fintype.card W) : ℕ) := by
  have h := (completeBipartiteGraph V W).indepNum_add_vertexCoverNum_eq_enatCard
  rw [indepNum_completeBipartiteGraph, ENat.card_eq_coe_fintype_card, Fintype.card_sum] at h
  rw [(ENat.addLECancellable_natCast _).eq_tsub_of_add_eq ((add_comm _ _).trans h),
    ← ENat.natCast_sub]
  congr 1
  omega

/-- `K_(a,b)` has matching number `min a b`. -/
theorem matchingNum_completeBipartiteGraph :
    (completeBipartiteGraph V W).matchingNum = (min (Fintype.card V) (Fintype.card W) : ℕ) := by
  refine le_antisymm ((matchingNum_le_vertexCoverNum _).trans
    (vertexCoverNum_completeBipartiteGraph V W).le) ?_
  let a : Fin (min (Fintype.card V) (Fintype.card W)) ↪ V :=
    (Fin.castLEEmb (min_le_left _ _)).trans (Fintype.equivFin V).symm.toEmbedding
  let b : Fin (min (Fintype.card V) (Fintype.card W)) ↪ W :=
    (Fin.castLEEmb (min_le_right _ _)).trans (Fintype.equivFin W).symm.toEmbedding
  have h := enatCard_le_matchingNum (G := completeBipartiteGraph V W)
    (a := Sum.inl ∘ a) (b := Sum.inr ∘ b)
    ((Sum.inl_injective.comp a.injective).sumElim (Sum.inr_injective.comp b.injective)
      fun _ _ ↦ Sum.inl_ne_inr)
    (fun i ↦ by simp)
  simpa using h

/-- `K_(a,b)` with `a, b ≥ 1` has edge cover number `max a b`. -/
theorem edgeCoverNum_completeBipartiteGraph [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).edgeCoverNum = (max (Fintype.card V) (Fintype.card W) : ℕ) := by
  have h := (completeBipartiteGraph V W).matchingNum_add_edgeCoverNum fun
    | .inl _ => ⟨.inr (Classical.arbitrary W), by simp⟩
    | .inr _ => ⟨.inl (Classical.arbitrary V), by simp⟩
  rw [matchingNum_completeBipartiteGraph, ENat.card_eq_coe_fintype_card, Fintype.card_sum] at h
  rw [(ENat.addLECancellable_natCast _).eq_tsub_of_add_eq ((add_comm _ _).trans h),
    ← ENat.natCast_sub]
  congr 1
  omega

end CompleteBipartite

/-! ### The Petersen graph -/

/-- The vertex `{a, b}` of the Petersen graph, for `a ≠ b` in `Fin 5`. -/
private abbrev pv (a b : Fin 5) (h : a ≠ b := by decide) : {s : Finset (Fin 5) | s.card = 2} :=
  ⟨{a, b}, Finset.card_pair h⟩

/-- The Petersen graph has matching number `5`. A perfect matching is formed by the edges
`{01, 23}`, `{02, 14}`, `{03, 24}`, `{04, 13}` and `{12, 34}`. -/
theorem matchingNum_petersenGraph : petersenGraph.matchingNum = 5 := by
  refine le_antisymm ?_ ?_
  · simpa [Nat.card_eq_fintype_card, petersenGraph_card.1] using
      petersenGraph.matchingNum_le_natCard_div_two
  · have h := enatCard_le_matchingNum (G := petersenGraph)
      (a := ![pv 0 1, pv 0 2, pv 0 3, pv 0 4, pv 1 2])
      (b := ![pv 2 3, pv 1 4, pv 2 4, pv 1 3, pv 3 4]) (by decide) (by decide)
    simpa using h

/-- The Petersen graph has edge cover number `5`. -/
theorem edgeCoverNum_petersenGraph : petersenGraph.edgeCoverNum = 5 := by
  have h := petersenGraph.matchingNum_add_edgeCoverNum (by decide)
  rw [matchingNum_petersenGraph, ENat.card_eq_coe_fintype_card, petersenGraph_card.1] at h
  exact (ENat.addLECancellable_natCast 5).eq_tsub_of_add_eq ((add_comm _ _).trans h)

/-- The Petersen graph has vertex cover number `6`. -/
theorem vertexCoverNum_petersenGraph : petersenGraph.vertexCoverNum = 6 := by
  have h := petersenGraph.indepNum_add_vertexCoverNum_eq_enatCard
  rw [indepNum_petersenGraph, ENat.card_eq_coe_fintype_card, petersenGraph_card.1] at h
  exact (ENat.addLECancellable_natCast 4).eq_tsub_of_add_eq ((add_comm _ _).trans h)

/-- Gallai's identities on the Petersen graph: `5 + 5 = 10` and `4 + 6 = 10`. -/
example : petersenGraph.matchingNum + petersenGraph.edgeCoverNum = 10 ∧
    (petersenGraph.indepNum : ℕ∞) + petersenGraph.vertexCoverNum = 10 := by
  rw [matchingNum_petersenGraph, edgeCoverNum_petersenGraph, indepNum_petersenGraph,
    vertexCoverNum_petersenGraph]
  exact ⟨by norm_cast, by norm_cast⟩

/-! ### Degenerate cases -/

/-- On the empty vertex type, the only matching is empty and the empty set of edges meets every
vertex, so all four numbers vanish. -/
example {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.matchingNum = 0 ∧ G.edgeCoverNum = 0 ∧ G.indepNum = 0 ∧ G.vertexCoverNum = 0 := by
  refine ⟨matchingNum_of_subsingleton, edgeCoverNum_of_isEmpty, ?_, vertexCoverNum_of_subsingleton⟩
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq, Finset.eq_empty_of_isEmpty s, Finset.card_empty]

/-- One edge `01` on the vertices `0, 1, 2`, so that `2` is isolated. -/
private abbrev edgeWithIsolated : SimpleGraph (Fin 3) := edge 0 1

/-- The vertex `2` is isolated in `edgeWithIsolated`. -/
private theorem not_adj_edgeWithIsolated (w : Fin 3) : ¬edgeWithIsolated.Adj 2 w := by
  simp [edge_adj]

/-- With an isolated vertex there is no edge cover. -/
example : edgeWithIsolated.edgeCoverNum = ⊤ :=
  edgeCoverNum_eq_top_of_forall_not_adj not_adj_edgeWithIsolated

/-- One edge and an isolated vertex: `ν = τ = 1` and `α = 2`. -/
example : edgeWithIsolated.matchingNum = 1 ∧ edgeWithIsolated.vertexCoverNum = 1 ∧
    edgeWithIsolated.indepNum = 2 := by
  have hadj : edgeWithIsolated.Adj 0 1 := by simp [edge_adj]
  have hτ : edgeWithIsolated.vertexCoverNum ≤ 1 := by
    have hcover : edgeWithIsolated.IsVertexCover {0} := fun x y hxy ↦ by
      rw [edge_adj] at hxy
      rcases hxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;> simp
    simpa using hcover.vertexCoverNum_le
  have hν : 1 ≤ edgeWithIsolated.matchingNum :=
    one_le_matchingNum_iff.2 (ne_bot_iff_exists_adj.2 ⟨_, _, hadj⟩)
  have hντ := edgeWithIsolated.matchingNum_le_vertexCoverNum
  have hν1 : edgeWithIsolated.matchingNum = 1 := le_antisymm (hντ.trans hτ) hν
  have hτ1 : edgeWithIsolated.vertexCoverNum = 1 := le_antisymm hτ (hν.trans hντ)
  refine ⟨hν1, hτ1, ?_⟩
  have h := edgeWithIsolated.indepNum_add_vertexCoverNum_eq_enatCard
  rw [hτ1, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  norm_cast at h
  omega

/-- The hypothesis of Gallai's identity `ν + ρ = n` that every vertex has a neighbour is needed:
one edge and an isolated vertex give `1 + ⊤ = ⊤`, not `3`. -/
example : edgeWithIsolated.matchingNum + edgeWithIsolated.edgeCoverNum ≠ 3 := by
  rw [edgeCoverNum_eq_top_of_forall_not_adj not_adj_edgeWithIsolated, add_top]
  decide

/-! ### Kőnig's edge cover theorem on small graphs -/

/-- `K_(1,3)`: `ν = τ = 1` and `α = ρ = 3`. -/
example : (starGraph (0 : Fin 4)).matchingNum = 1 ∧ (starGraph (0 : Fin 4)).vertexCoverNum = 1 ∧
    (starGraph (0 : Fin 4)).indepNum = 3 ∧ (starGraph (0 : Fin 4)).edgeCoverNum = 3 := by
  refine ⟨matchingNum_starGraph 0, vertexCoverNum_starGraph 0, ?_, ?_⟩
  · simp [indepNum_starGraph]
  · simpa using edgeCoverNum_starGraph (0 : Fin 4)

/-- The `6`-cycle: `α = ρ = 3`. -/
example : (cycleGraph 6).indepNum = 3 ∧ (cycleGraph 6).edgeCoverNum = 3 :=
  ⟨indepNum_cycleGraph (by decide), edgeCoverNum_cycleGraph (by decide)⟩

/-- `K_(2,3)`: `α = ρ = 3`. -/
example : (completeBipartiteGraph (Fin 2) (Fin 3)).indepNum = 3 ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).edgeCoverNum = 3 := by
  refine ⟨by simp, ?_⟩
  simpa using edgeCoverNum_completeBipartiteGraph (Fin 2) (Fin 3)

/-- The triangle: `ν = α = 1` and `τ = ρ = 2`. -/
example : (cycleGraph 3).matchingNum = 1 ∧ (cycleGraph 3).indepNum = 1 ∧
    (cycleGraph 3).vertexCoverNum = 2 ∧ (cycleGraph 3).edgeCoverNum = 2 :=
  ⟨matchingNum_cycleGraph 3, indepNum_cycleGraph (by decide), vertexCoverNum_cycleGraph (by decide),
    edgeCoverNum_cycleGraph (by decide)⟩

/-- Bipartiteness is needed in Kőnig's edge cover theorem: the triangle has `α ≠ ρ`. -/
example : ((cycleGraph 3).indepNum : ℕ∞) ≠ (cycleGraph 3).edgeCoverNum := by
  rw [indepNum_cycleGraph (by decide), edgeCoverNum_cycleGraph (by decide)]
  decide

/-! ### Maximal and maximum matchings -/

/-- In the path `0 1 2 3`, the matching formed by the middle edge `12` is maximal, since its
vertices cover every edge, but it is not a maximum matching, since the matching number is `2`. -/
example (h : (pathGraph 4).Adj 1 2) :
    Maximal Subgraph.IsMatching ((pathGraph 4).subgraphOfAdj h) ∧
      ¬((pathGraph 4).subgraphOfAdj h).IsMaximumMatching := by
  refine ⟨Subgraph.maximal_isMatching_iff.2 ⟨.subgraphOfAdj h, ?_⟩, fun hmax ↦ ?_⟩
  · rw [subgraphOfAdj_verts]
    intro u v huv
    rw [pathGraph_adj] at huv
    simp only [mem_insert_iff, mem_singleton_iff, Fin.ext_iff]
    simp only [Fin.isValue, Fin.val_one, Fin.val_two]
    omega
  · have hcard := Subgraph.isMaximumMatching_iff_encard_edgeSet_eq.1 hmax
    rw [matchingNum_pathGraph, edgeSet_subgraphOfAdj, encard_singleton] at hcard
    exact absurd hcard.2 (by decide)

end TauCeti.Examples.MatchingNumber
