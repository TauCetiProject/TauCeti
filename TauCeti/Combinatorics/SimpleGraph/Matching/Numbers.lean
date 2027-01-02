/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.Matching.EdgeCover.Basic

import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.SetTheory.Cardinal.Embedding
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.CliqueCoclique
import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
import TauCeti.Combinatorics.SimpleGraph.Matching.Konig

/-!
# Matching, edge cover, independence and vertex cover numbers of standard graphs

This file computes the four numbers `ν(G) = G.matchingNum`, `ρ(G) = G.edgeCoverNum`,
`α(G) = G.indepNum` and `τ(G) = G.vertexCoverNum` for the standard families of graphs. On a finite
vertex type without isolated vertices, `ρ` is obtained from `ν` by Gallai's identity `ρ = n - ν`
(`SimpleGraph.edgeCoverNum_eq_natCard_sub_matchingNum`), and on any finite vertex type one of `α`
and `τ` is obtained from the other by `α + τ = n`. The value of `ν` also decides which paths, cycles
and finite complete bipartite graphs have a perfect matching.

## Main results

* **Paths.** The path `P_n` on `n` vertices has `ν = τ = ⌊n / 2⌋` and `α = ⌈n / 2⌉`
  (`SimpleGraph.matchingNum_pathGraph`, `SimpleGraph.vertexCoverNum_pathGraph`,
  `SimpleGraph.indepNum_pathGraph`), and `ρ = ⌈n / 2⌉` unless `n = 1`
  (`SimpleGraph.edgeCoverNum_pathGraph`). It has a perfect matching if and only if `n` is even
  (`SimpleGraph.exists_isPerfectMatching_pathGraph_iff`).
* **Cycles.** The cycle `C_n` has `ν = ⌊n / 2⌋` (`SimpleGraph.matchingNum_cycleGraph`) and, unless
  `n = 1`, `α = ⌊n / 2⌋` and `τ = ρ = ⌈n / 2⌉` (`SimpleGraph.indepNum_cycleGraph`,
  `SimpleGraph.vertexCoverNum_cycleGraph`, `SimpleGraph.edgeCoverNum_cycleGraph`). The upper bound
  on `α` is the clique–coclique bound `α ω ≤ n` for vertex-transitive graphs, with `ω ≥ 2`. For odd
  `n ≥ 3` the cycle has `τ = ν + 1`: unlike the bipartite case, the inequality `ν ≤ τ` is strict.
  The cycle has a perfect matching if and only if `n` is even
  (`SimpleGraph.exists_isPerfectMatching_cycleGraph_iff`).
* **Stars.** A star on a vertex type with at least two elements has `ν = τ = 1`
  (`SimpleGraph.matchingNum_starGraph`, `SimpleGraph.vertexCoverNum_starGraph`) and `ρ = n - 1` in
  `ℕ∞` (`SimpleGraph.edgeCoverNum_starGraph`), and `α = n - 1` when it is finite
  (`SimpleGraph.indepNum_starGraph`, which holds for an infinite star through the junk value `0`).
* **Complete bipartite graphs.** `K_(a,b)`, with finite or infinite sides, has `ν = τ = min a b`
  (`SimpleGraph.matchingNum_completeBipartiteGraph`,
  `SimpleGraph.vertexCoverNum_completeBipartiteGraph`), and `ρ = max a b` when both sides are
  nonempty (`SimpleGraph.edgeCoverNum_completeBipartiteGraph`). For finite sides, the independence
  number `max a b` is `SimpleGraph.indepNum_completeBipartiteGraph`, and there is a perfect matching
  if and only if `a = b` (`SimpleGraph.exists_isPerfectMatching_completeBipartiteGraph_iff`).
* **The Petersen graph.** `ν = ρ = 5` and `τ = 6` (`TauCeti.matchingNum_petersenGraph`,
  `TauCeti.edgeCoverNum_petersenGraph`, `TauCeti.vertexCoverNum_petersenGraph`); `α = 4` is
  `TauCeti.indepNum_petersenGraph`.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI/UvA, version of
  March 23, 2017: §3.1, Theorem 3.1, p. 39 (Gallai's identities).
-/

public section

open Set Function

namespace SimpleGraph

/-! ### Paths -/

/-- The path on `n` vertices has matching number `⌊n / 2⌋`. -/
@[simp]
theorem matchingNum_pathGraph (n : ℕ) : (pathGraph n).matchingNum = (n / 2 : ℕ) := by
  refine le_antisymm (by simpa using (pathGraph n).matchingNum_le_natCard_div_two) ?_
  have h := enatCard_le_matchingNum (G := pathGraph n) (ι := Fin (n / 2))
    (a := fun i ↦ ⟨2 * i, by omega⟩) (b := fun i ↦ ⟨2 * i + 1, by omega⟩)
    (by rintro (i | i) (j | j) h <;> simp [Fin.ext_iff] at h ⊢ <;> omega)
    (fun i ↦ by simp [pathGraph_adj])
  simpa using h

/-- The path on `n` vertices has a perfect matching if and only if `n` is even. -/
theorem exists_isPerfectMatching_pathGraph_iff {n : ℕ} :
    (∃ M : (pathGraph n).Subgraph, M.IsPerfectMatching) ↔ Even n := by
  rw [← two_mul_matchingNum_eq_card_iff, matchingNum_pathGraph, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, Nat.even_iff]
  norm_cast
  omega

/-- The path on `n` vertices has vertex cover number `⌊n / 2⌋`. -/
@[simp]
theorem vertexCoverNum_pathGraph (n : ℕ) : (pathGraph n).vertexCoverNum = (n / 2 : ℕ) :=
  (IsBipartite.pathGraph n).matchingNum_eq_vertexCoverNum.symm.trans (matchingNum_pathGraph n)

/-- The path on `n` vertices has independence number `⌈n / 2⌉`. -/
@[simp]
theorem indepNum_pathGraph (n : ℕ) : (pathGraph n).indepNum = (n + 1) / 2 := by
  have h := (pathGraph n).indepNum_add_vertexCoverNum_eq_enatCard
  rw [vertexCoverNum_pathGraph, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  norm_cast at h
  omega

/-- The path on `n ≠ 1` vertices has edge cover number `⌈n / 2⌉`. -/
@[simp]
theorem edgeCoverNum_pathGraph {n : ℕ} (hn : n ≠ 1) :
    (pathGraph n).edgeCoverNum = ((n + 1) / 2 : ℕ) := by
  rw [edgeCoverNum_eq_natCard_sub_matchingNum fun v ↦ by
    by_cases hv : v.val + 1 < n
    · exact ⟨⟨v + 1, hv⟩, by simp [pathGraph_adj]⟩
    · exact ⟨⟨v - 1, by omega⟩, by simp [pathGraph_adj]; omega⟩]
  rw [matchingNum_pathGraph, ENat.toNat_natCast, Nat.card_eq_fintype_card, Fintype.card_fin]
  congr 1
  omega

/-! ### Cycles -/

/-- The cycle on `n` vertices has matching number `⌊n / 2⌋`. -/
@[simp]
theorem matchingNum_cycleGraph (n : ℕ) : (cycleGraph n).matchingNum = (n / 2 : ℕ) :=
  le_antisymm (by simpa using (cycleGraph n).matchingNum_le_natCard_div_two)
    ((matchingNum_pathGraph n).symm.le.trans (matchingNum_mono pathGraph_le_cycleGraph))

/-- The cycle on `n` vertices has a perfect matching if and only if `n` is even. -/
theorem exists_isPerfectMatching_cycleGraph_iff {n : ℕ} :
    (∃ M : (cycleGraph n).Subgraph, M.IsPerfectMatching) ↔ Even n := by
  rw [← two_mul_matchingNum_eq_card_iff, matchingNum_cycleGraph, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, Nat.even_iff]
  norm_cast
  omega

/-- The cycle on `n ≠ 1` vertices has independence number `⌊n / 2⌋`. -/
@[simp]
theorem indepNum_cycleGraph {n : ℕ} (hn : n ≠ 1) : (cycleGraph n).indepNum = n / 2 := by
  refine le_antisymm ?_ ?_
  · obtain _ | n := n
    · simp
    have h := indepNum_mul_cliqueNum_le_of_isPretransitive
      (isVertexTransitive_iff_isPretransitive.1 (TauCeti.isVertexTransitive_cycleGraph (n + 1)))
    rw [Fintype.card_fin] at h
    have hω := (TauCeti.cycleGraph_adj_finRotate hn 0).two_le_cliqueNum
    exact (Nat.le_div_iff_mul_le two_pos).2 ((Nat.mul_le_mul_left _ hω).trans h)
  · let g : Fin (n / 2) → Fin n := fun i ↦ ⟨2 * i, by omega⟩
    have hg : Injective g := fun i j h ↦ by simpa [g, Fin.ext_iff] using h
    have hind : (cycleGraph n).IsIndepSet (Finset.univ.image g : Finset (Fin n)) := by
      intro u hu v hv _ huv
      simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hu hv
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rw [TauCeti.cycleGraph_adj_iff_val hn] at huv
      simp only [g] at huv
      omega
    simpa [Finset.card_image_of_injective _ hg] using hind.card_le_indepNum

/-- The cycle on `n ≠ 1` vertices has vertex cover number `⌈n / 2⌉`. -/
@[simp]
theorem vertexCoverNum_cycleGraph {n : ℕ} (hn : n ≠ 1) :
    (cycleGraph n).vertexCoverNum = ((n + 1) / 2 : ℕ) := by
  rw [vertexCoverNum_eq_natCard_sub_indepNum, indepNum_cycleGraph hn, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  congr 1
  omega

/-- The cycle on `n ≠ 1` vertices has edge cover number `⌈n / 2⌉`. -/
@[simp]
theorem edgeCoverNum_cycleGraph {n : ℕ} (hn : n ≠ 1) :
    (cycleGraph n).edgeCoverNum = ((n + 1) / 2 : ℕ) := by
  rw [edgeCoverNum_eq_natCard_sub_matchingNum fun v ↦ ⟨_, TauCeti.cycleGraph_adj_finRotate hn v⟩,
    matchingNum_cycleGraph, ENat.toNat_natCast, Nat.card_eq_fintype_card, Fintype.card_fin]
  congr 1
  omega

/-! ### Stars -/

section Star

variable {V : Type*} (r : V)

/-- The centre `r` covers every edge of the star. -/
private theorem vertexCoverNum_starGraph_le_one : (starGraph r).vertexCoverNum ≤ 1 := by
  simpa using (IsBipartiteWith.starGraph r).isVertexCover_left.vertexCoverNum_le

/-- A star with a second vertex has an edge. -/
private theorem one_le_matchingNum_starGraph [Nontrivial V] : 1 ≤ (starGraph r).matchingNum := by
  obtain ⟨v, hv⟩ := exists_ne r
  exact one_le_matchingNum_iff.2 (ne_bot_iff_exists_adj.2 ⟨_, _, starGraph_center_adj hv.symm⟩)

/-- A star on at least two vertices has matching number `1`. -/
@[simp]
theorem matchingNum_starGraph [Nontrivial V] : (starGraph r).matchingNum = 1 :=
  le_antisymm ((matchingNum_le_vertexCoverNum _).trans (vertexCoverNum_starGraph_le_one r))
    (one_le_matchingNum_starGraph r)

/-- A star on at least two vertices has vertex cover number `1`. -/
@[simp]
theorem vertexCoverNum_starGraph [Nontrivial V] : (starGraph r).vertexCoverNum = 1 :=
  le_antisymm (vertexCoverNum_starGraph_le_one r)
    ((one_le_matchingNum_starGraph r).trans (matchingNum_le_vertexCoverNum _))

/-- The star on `n ≥ 2` vertices has independence number `n - 1`. An infinite star has
arbitrarily large finite independent sets, so both sides are the junk value `0`. -/
@[simp]
theorem indepNum_starGraph [Nontrivial V] :
    (starGraph r).indepNum = Nat.card V - 1 := by
  cases finite_or_infinite V
  · have h := (starGraph r).indepNum_add_vertexCoverNum_eq_enatCard
    rw [vertexCoverNum_starGraph, ENat.card_eq_coe_natCard] at h
    norm_cast at h
    omega
  · rw [Nat.card_eq_zero_of_infinite, indepNum, Nat.sSup_of_not_bddAbove]
    rintro ⟨N, hN⟩
    obtain ⟨s, hs, hcard⟩ := ((finite_singleton r).infinite_compl).exists_subset_card_eq (N + 1)
    have : N + 1 ≤ N :=
      hN ⟨s, ⟨fun x hx y hy _ hxy ↦ (starGraph_adj.1 hxy).2.elim (hs hx) (hs hy), hcard⟩⟩
    omega

/-- The star on `n ≥ 2` vertices has edge cover number `n - 1`; an infinite star has edge cover
number `⊤`. -/
@[simp]
theorem edgeCoverNum_starGraph [Nontrivial V] :
    (starGraph r).edgeCoverNum = ENat.card V - 1 := by
  cases finite_or_infinite V
  · rw [edgeCoverNum_eq_natCard_sub_matchingNum fun v ↦ by
      by_cases hv : v = r
      · obtain ⟨w, hw⟩ := exists_ne r
        subst hv
        exact ⟨w, starGraph_center_adj hw.symm⟩
      · exact ⟨r, starGraph_center_adj' (Ne.symm hv)⟩]
    rw [matchingNum_starGraph, ENat.toNat_one, ENat.natCast_sub, ENat.card_eq_coe_natCard,
      Nat.cast_one]
  · rw [edgeCoverNum_eq_top_of_infinite, ENat.card_eq_top_of_infinite, ENat.top_sub_one]

end Star

/-! ### Complete bipartite graphs -/

section CompleteBipartite

variable (V W : Type*)

/-- Either side of `K_(a,b)` covers every edge. -/
private theorem vertexCoverNum_completeBipartiteGraph_le :
    (completeBipartiteGraph V W).vertexCoverNum ≤ min (ENat.card V) (ENat.card W) := by
  have h := IsBipartiteWith.completeBipartiteGraph V W
  exact le_min (h.isVertexCover_left.vertexCoverNum_le.trans_eq Sum.inl_injective.encard_range)
    (h.isVertexCover_right.vertexCoverNum_le.trans_eq Sum.inr_injective.encard_range)

/-- For every natural number `n ≤ min a b` there are `n` pairwise disjoint edges in `K_(a,b)`, so
its matching number is at least `min a b`. -/
private theorem min_le_matchingNum_completeBipartiteGraph :
    min (ENat.card V) (ENat.card W) ≤ (completeBipartiteGraph V W).matchingNum := by
  refine ENat.forall_natCast_le_iff_le.1 fun n hn ↦ ?_
  obtain ⟨hV, hW⟩ := le_min_iff.1 hn
  obtain ⟨a, -⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set V)) (by simpa using hV)
  obtain ⟨b, -⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set W)) (by simpa using hW)
  have h := enatCard_le_matchingNum (G := completeBipartiteGraph V W)
    (a := Sum.inl ∘ a) (b := Sum.inr ∘ b)
    ((Sum.inl_injective.comp a.injective).sumElim (Sum.inr_injective.comp b.injective)
      fun _ _ ↦ Sum.inl_ne_inr)
    (fun i ↦ by simp)
  simpa using h

/-- `K_(a,b)` has matching number `min a b`. -/
@[simp]
theorem matchingNum_completeBipartiteGraph :
    (completeBipartiteGraph V W).matchingNum = min (ENat.card V) (ENat.card W) :=
  le_antisymm ((matchingNum_le_vertexCoverNum _).trans
    (vertexCoverNum_completeBipartiteGraph_le V W)) (min_le_matchingNum_completeBipartiteGraph V W)

variable {V W} in
/-- For finite `a` and `b`, the graph `K_(a,b)` has a perfect matching if and only if `a = b`. -/
theorem exists_isPerfectMatching_completeBipartiteGraph_iff [Finite V] [Finite W] :
    (∃ M : (completeBipartiteGraph V W).Subgraph, M.IsPerfectMatching) ↔
      Nat.card V = Nat.card W := by
  rw [← two_mul_matchingNum_eq_card_iff, matchingNum_completeBipartiteGraph, ENat.card_sum,
    ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, ← Nat.mono_cast.map_min]
  norm_cast
  omega

/-- `K_(a,b)` has vertex cover number `min a b`. -/
@[simp]
theorem vertexCoverNum_completeBipartiteGraph :
    (completeBipartiteGraph V W).vertexCoverNum = min (ENat.card V) (ENat.card W) :=
  le_antisymm (vertexCoverNum_completeBipartiteGraph_le V W)
    ((min_le_matchingNum_completeBipartiteGraph V W).trans (matchingNum_le_vertexCoverNum _))

/-- `K_(a,b)` with `a, b ≥ 1` has edge cover number `max a b`. -/
@[simp]
theorem edgeCoverNum_completeBipartiteGraph [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).edgeCoverNum = max (ENat.card V) (ENat.card W) := by
  cases finite_or_infinite V
  · cases finite_or_infinite W
    · rw [edgeCoverNum_eq_natCard_sub_matchingNum fun
        | .inl _ => ⟨.inr (Classical.arbitrary W), by simp⟩
        | .inr _ => ⟨.inl (Classical.arbitrary V), by simp⟩]
      rw [matchingNum_completeBipartiteGraph, ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard,
        Nat.card_sum]
      rcases le_total (Nat.card V) (Nat.card W) with h | h <;> simp [h]
    · simp [edgeCoverNum_eq_top_of_infinite]
  · simp [edgeCoverNum_eq_top_of_infinite]

end CompleteBipartite

end SimpleGraph

namespace TauCeti

open SimpleGraph

/-! ### The Petersen graph -/

/-- The vertex `{a, b}` of the Petersen graph, for `a ≠ b` in `Fin 5`. -/
private abbrev pv (a b : Fin 5) (h : a ≠ b := by decide) : {s : Finset (Fin 5) | s.card = 2} :=
  ⟨{a, b}, Finset.card_pair h⟩

/-- The Petersen graph has matching number `5`. A perfect matching is formed by the edges
`{01, 23}`, `{02, 14}`, `{03, 24}`, `{04, 13}` and `{12, 34}`. -/
@[simp]
theorem matchingNum_petersenGraph : petersenGraph.matchingNum = 5 := by
  refine le_antisymm ?_ ?_
  · simpa [Nat.card_eq_fintype_card, petersenGraph_card.1] using
      petersenGraph.matchingNum_le_natCard_div_two
  · have h := enatCard_le_matchingNum (G := petersenGraph)
      (a := ![pv 0 1, pv 0 2, pv 0 3, pv 0 4, pv 1 2])
      (b := ![pv 2 3, pv 1 4, pv 2 4, pv 1 3, pv 3 4]) (by decide) (by decide)
    simpa using h

/-- The Petersen graph has edge cover number `5`. -/
@[simp]
theorem edgeCoverNum_petersenGraph : petersenGraph.edgeCoverNum = 5 := by
  rw [edgeCoverNum_eq_natCard_sub_matchingNum (by decide), matchingNum_petersenGraph,
    Nat.card_eq_fintype_card, petersenGraph_card.1]
  simp

/-- The Petersen graph has vertex cover number `6`. -/
@[simp]
theorem vertexCoverNum_petersenGraph : petersenGraph.vertexCoverNum = 6 := by
  rw [vertexCoverNum_eq_natCard_sub_indepNum, indepNum_petersenGraph, Nat.card_eq_fintype_card,
    petersenGraph_card.1]
  simp

end TauCeti
