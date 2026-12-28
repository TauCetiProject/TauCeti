/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.Matching.Polynomial

/-!
# Matching numbers and matching polynomials of small graphs

The matching numbers `m_k` and the matching polynomials
`μ(G, x) = Σ_k (-1)^k m_k x^(n - 2k)` of the graphs below, computed through
`SimpleGraph.matchingCount_eq_card_filter_powersetCard`, which counts the matchings with `k` edges
as the sets of `k` edges of `G` covering `2 k` vertices.

The polynomials of the graphs with an edge are named theorems, such as
`matchingPolynomial_petersenGraph`, so that later examples can cite them.

* **Degenerate cases.** The empty vertex type has `μ = 1`, one vertex `x`, three isolated
  vertices `x³`, and one edge `x² - 1` with `m_0 = m_1 = 1`.
* **Paths, cycles, stars and complete graphs.** The path on three vertices has `μ = x³ - 2x`, the
  path on four vertices `x⁴ - 3x² + 1` (`m_k = 1, 3, 1`), the `4`-cycle `x⁴ - 4x² + 2`
  (`1, 4, 2`), the triangle `x³ - 3x` (`1, 3, 0`), the star `K_(1,3)` `x⁴ - 3x²` (`1, 3, 0`),
  `K₄` `x⁴ - 6x² + 3` (`1, 6, 3`) and the `5`-cycle `x⁵ - 5x³ + 5x` (`1, 5, 5`).
* **The Petersen graph** `KG(5, 2)` (`TauCeti.petersenGraph`) has
  `m_k = 1, 15, 75, 145, 90, 6`, so `μ = x¹⁰ - 15x⁸ + 75x⁶ - 145x⁴ + 90x² - 6`, and six perfect
  matchings.
* **The definition counts matchings, not other subgraphs.** The triangle has three sets of two
  edges but no matching with two edges. A single edge has `m_0 = 1`, since a matching has no
  unmatched vertex in its vertex set, while it has four subgraphs without edges, one for each set
  of vertices.
* **The deletion recursions.** At an end of the path on four vertices the vertex recursion
  `SimpleGraph.matchingPolynomial_eq_X_mul_sub_sum` reads
  `x⁴ - 3x² + 1 = x (x³ - 2x) - (x² - 1)`, deleting the end leaving a path on three vertices and
  deleting the end with its neighbour leaving one edge. On the triangle the edge recursion
  `SimpleGraph.matchingPolynomial_eq_deleteEdges_sub` reads `x³ - 3x = (x³ - 2x) - x`: deleting an
  edge leaves a path on three vertices, and deleting its two ends leaves one vertex.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, §1, p. 2 (the
  path on four vertices) and Theorem 2.1, p. 3 (the recursions).
-/

public section

open Finset Polynomial SimpleGraph TauCeti

namespace TauCeti.Examples.MatchingPolynomial

variable {V : Type*}

/-- The matching numbers `m_0, …, m_(m-1)` as counts of sets of edges covering twice as many
vertices. -/
theorem map_range_matchingCount [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (m : ℕ) :
    (List.range m).map G.matchingCount =
      (List.range m).map fun k ↦
        #{t ∈ G.edgeFinset.powersetCard k | #(t.biUnion Sym2.toFinset) = 2 * k} :=
  List.map_congr_left fun k _ ↦ G.matchingCount_eq_card_filter_powersetCard k

/-- The matching polynomial of a graph on `n` vertices from the list `l` of its matching numbers
`m_0, …, m_(n/2)`. -/
theorem matchingPolynomial_eq_sum_getD (G : SimpleGraph V) (n : ℕ)
    (hn : Nat.card V = n) (l : List ℕ) (h : (List.range (n / 2 + 1)).map G.matchingCount = l) :
    G.matchingPolynomial = ∑ k ∈ range (n / 2 + 1),
      C ((-1) ^ k * (l.getD k 0 : ℤ)) * X ^ (n - 2 * k) := by
  subst hn h
  rw [matchingPolynomial_def]
  refine sum_congr rfl fun k hk ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_range (mem_range.1 hk)]

/-! ### Degenerate cases -/

example (G : SimpleGraph (Fin 0)) : G.matchingPolynomial = 1 :=
  G.matchingPolynomial_of_isEmpty

example : (⊥ : SimpleGraph (Fin 1)).matchingPolynomial = X := by
  simp

example : (⊥ : SimpleGraph (Fin 3)).matchingPolynomial = X ^ 3 := by
  simp

example : (List.range 2).map (⊤ : SimpleGraph (Fin 2)).matchingCount = [1, 1] := by
  rw [map_range_matchingCount]
  decide +kernel

/-- The matching polynomial of one edge is `x² - 1`. -/
theorem matchingPolynomial_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).matchingPolynomial = X ^ 2 - 1 := by
  rw [matchingPolynomial_eq_sum_getD _ 2 (by simp) [1, 1]
    (by rw [map_range_matchingCount]; decide +kernel)]
  simp [sum_range_succ, sub_eq_add_neg]

/-! ### Paths, cycles, stars and complete graphs -/

/-- The matching polynomial of the path on three vertices is `x³ - 2x`. -/
theorem matchingPolynomial_pathGraph_three :
    (pathGraph 3).matchingPolynomial = X ^ 3 - 2 * X := by
  rw [matchingPolynomial_eq_sum_getD _ 3 (by simp) [1, 2]
    (by rw [map_range_matchingCount]; decide +kernel)]
  simp [sum_range_succ]
  ring

example : (List.range 3).map (pathGraph 4).matchingCount = [1, 3, 1] := by
  rw [map_range_matchingCount]
  decide +kernel

/-- The matching polynomial of the path on four vertices is `x⁴ - 3x² + 1`. -/
theorem matchingPolynomial_pathGraph_four :
    (pathGraph 4).matchingPolynomial = X ^ 4 - 3 * X ^ 2 + 1 := by
  rw [matchingPolynomial_eq_sum_getD _ 4 (by simp) [1, 3, 1]
    (by rw [map_range_matchingCount]; decide +kernel)]
  simp [sum_range_succ]
  ring

example : (List.range 3).map (cycleGraph 4).matchingCount = [1, 4, 2] := by
  rw [map_range_matchingCount]
  decide +kernel

/-- The matching polynomial of the `4`-cycle is `x⁴ - 4x² + 2`. -/
theorem matchingPolynomial_cycleGraph_four :
    (cycleGraph 4).matchingPolynomial = X ^ 4 - 4 * X ^ 2 + 2 := by
  rw [matchingPolynomial_eq_sum_getD _ 4 (by simp) [1, 4, 2]
    (by rw [map_range_matchingCount]; decide +kernel)]
  simp [sum_range_succ]
  ring

example : (List.range 2).map (⊤ : SimpleGraph (Fin 3)).matchingCount = [1, 3] ∧
    (⊤ : SimpleGraph (Fin 3)).matchingCount 2 = 0 := by
  refine ⟨by rw [map_range_matchingCount]; decide +kernel, ?_⟩
  exact matchingCount_eq_zero_of_card_lt_two_mul _ (by simp)

/-- The matching polynomial of the triangle is `x³ - 3x`. -/
theorem matchingPolynomial_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).matchingPolynomial = X ^ 3 - 3 * X := by
  rw [matchingPolynomial_eq_sum_getD _ 3 (by simp) [1, 3]
    (by rw [map_range_matchingCount]; decide +kernel)]
  simp [sum_range_succ]
  ring

example : (List.range 3).map (starGraph (0 : Fin 4)).matchingCount = [1, 3, 0] := by
  rw [map_range_matchingCount]
  decide +kernel

/-- The matching polynomial of the star `K_(1,3)` is `x⁴ - 3x²`. -/
theorem matchingPolynomial_starGraph_fin_four :
    (starGraph (0 : Fin 4)).matchingPolynomial = X ^ 4 - 3 * X ^ 2 := by
  rw [matchingPolynomial_eq_sum_getD _ 4 (by simp) [1, 3, 0]
    (by rw [map_range_matchingCount]; decide +kernel)]
  simp [sum_range_succ]
  ring

example : (List.range 3).map (⊤ : SimpleGraph (Fin 4)).matchingCount = [1, 6, 3] := by
  rw [map_range_matchingCount]
  decide +kernel

/-- The matching polynomial of `K₄` is `x⁴ - 6x² + 3`. -/
theorem matchingPolynomial_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).matchingPolynomial = X ^ 4 - 6 * X ^ 2 + 3 := by
  rw [matchingPolynomial_eq_sum_getD _ 4 (by simp) [1, 6, 3]
    (by rw [map_range_matchingCount]; decide +kernel)]
  simp [sum_range_succ]
  ring

example : (List.range 3).map (cycleGraph 5).matchingCount = [1, 5, 5] := by
  rw [map_range_matchingCount]
  decide +kernel

/-- The matching polynomial of the `5`-cycle is `x⁵ - 5x³ + 5x`. -/
theorem matchingPolynomial_cycleGraph_five :
    (cycleGraph 5).matchingPolynomial = X ^ 5 - 5 * X ^ 3 + 5 * X := by
  rw [matchingPolynomial_eq_sum_getD _ 5 (by simp) [1, 5, 5]
    (by rw [map_range_matchingCount]; decide +kernel)]
  simp [sum_range_succ]
  ring

/-! ### The Petersen graph -/

/-- The matching numbers `m_0, …, m_5` of the Petersen graph are `1, 15, 75, 145, 90, 6`. -/
theorem map_range_matchingCount_petersenGraph :
    (List.range 6).map petersenGraph.matchingCount = [1, 15, 75, 145, 90, 6] := by
  rw [map_range_matchingCount]
  decide +kernel

/-- The matching polynomial of the Petersen graph is
`x¹⁰ - 15x⁸ + 75x⁶ - 145x⁴ + 90x² - 6`. -/
theorem matchingPolynomial_petersenGraph : petersenGraph.matchingPolynomial =
    X ^ 10 - 15 * X ^ 8 + 75 * X ^ 6 - 145 * X ^ 4 + 90 * X ^ 2 - 6 := by
  rw [matchingPolynomial_eq_sum_getD _ 10
    (by rw [Nat.card_eq_fintype_card, petersenGraph_card.1]) [1, 15, 75, 145, 90, 6]
    map_range_matchingCount_petersenGraph]
  simp [sum_range_succ]
  ring

-- The perfect matchings are the matchings with `10 / 2 = 5` edges.
example : {M : petersenGraph.Subgraph | M.IsPerfectMatching}.ncard = 6 := by
  have hn : Nat.card {s : Finset (Fin 5) | s.card = 2} = 10 := by
    rw [Nat.card_eq_fintype_card, petersenGraph_card.1]
  rw [← matchingCount_card_div_two _ (by rw [hn]; decide), hn]
  simpa using congrArg (fun l ↦ l.getD 5 0) map_range_matchingCount_petersenGraph

/-! ### Matchings against other subgraphs -/

-- The triangle has three sets of two edges, and none of them is a matching.
example : #((⊤ : SimpleGraph (Fin 3)).edgeFinset.powersetCard 2) = 3 := by
  decide +kernel

-- A single edge has four subgraphs without edges, one for each set of vertices, but only the
-- empty one is a matching.
example : {M : (⊤ : SimpleGraph (Fin 2)).Subgraph | M.edgeSet = ∅}.ncard = 4 := by
  have hrange : {M : (⊤ : SimpleGraph (Fin 2)).Subgraph | M.edgeSet = ∅} =
      Set.range fun s : Set (Fin 2) ↦ (⊥ : (⊤ : SimpleGraph (Fin 2)).Subgraph).induce s := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hM
      refine ⟨M.verts, Subgraph.ext rfl ?_⟩
      ext a b
      simp only [Subgraph.induce_adj, Subgraph.not_bot_adj, and_false, false_iff]
      intro h
      simpa [hM] using (M.mem_edgeSet (v := a) (w := b)).2 h
    · rintro ⟨s, rfl⟩
      ext e
      induction e using Sym2.ind with
      | _ a b => simp
  have hinj : Function.Injective fun s : Set (Fin 2) ↦
      (⊥ : (⊤ : SimpleGraph (Fin 2)).Subgraph).induce s :=
    fun s t h ↦ congrArg Subgraph.verts h
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_set]
  simp

/-! ### The deletion recursions -/

-- The vertex recursion at the end `0` of the path on four vertices.
example : (pathGraph 4).matchingPolynomial = X * (X ^ 3 - 2 * X) - (X ^ 2 - 1) := by
  have hdel : ((pathGraph 4).induce ({0}ᶜ : Set (Fin 4))).matchingPolynomial = X ^ 3 - 2 * X := by
    rw [matchingPolynomial_eq_sum_getD _ 3 (Nat.card_eq_fintype_card.trans (by decide)) [1, 2]
      (by rw [map_range_matchingCount]; decide +kernel)]
    simp [sum_range_succ]
    ring
  have hdel₂ : ((pathGraph 4).induce ({0, 1}ᶜ : Set (Fin 4))).matchingPolynomial = X ^ 2 - 1 := by
    rw [matchingPolynomial_eq_sum_getD _ 2 (Nat.card_eq_fintype_card.trans (by decide)) [1, 1]
      (by rw [map_range_matchingCount]; decide +kernel)]
    simp [sum_range_succ, sub_eq_add_neg]
  -- The only neighbour of `0` is `1`.
  have hnbr : ∀ w : (pathGraph 4).neighborSet 0, (w : Fin 4) = 1 := by
    decide
  rw [matchingPolynomial_eq_X_mul_sub_sum _ 0, hdel,
    Fintype.sum_eq_single ⟨1, by decide⟩ fun w hw ↦ (hw (Subtype.ext (hnbr w))).elim, hdel₂]

-- The edge recursion at the edge `01` of the triangle.
example : (⊤ : SimpleGraph (Fin 3)).matchingPolynomial = (X ^ 3 - 2 * X) - X := by
  have hdel : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).matchingPolynomial =
      X ^ 3 - 2 * X := by
    rw [matchingPolynomial_eq_sum_getD _ 3 (by simp) [1, 2]
      (by rw [map_range_matchingCount]; decide +kernel)]
    simp [sum_range_succ]
    ring
  have hdel₂ : ((⊤ : SimpleGraph (Fin 3)).induce ({0, 1}ᶜ : Set (Fin 3))).matchingPolynomial =
      X := by
    rw [matchingPolynomial_eq_sum_getD _ 1 (Nat.card_eq_fintype_card.trans (by decide)) [1]
      (by rw [map_range_matchingCount]; decide +kernel)]
    simp
  rw [matchingPolynomial_eq_deleteEdges_sub _ (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide),
    hdel, hdel₂]

end TauCeti.Examples.MatchingPolynomial
