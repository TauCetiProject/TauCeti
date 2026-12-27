/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathTree.Divisibility
public import TauCeti.Examples.Combinatorics.SimpleGraph.Matching.Polynomial

import Mathlib.Tactic.ComputeDegree

/-!
# Matching polynomials of the path trees of small graphs

The matching polynomial `μ(T)` of Godsil's path tree `T = SimpleGraph.pathTree G u` of a few
small graphs `G`, and its quotient by `μ(G)`, which exists in `ℤ[X]` for connected `G`
(`SimpleGraph.matchingPolynomial_dvd_pathTree`).

Each computation runs Godsil's identity `μ(G - u) μ(T) = μ(G) μ(T - u)`
(`SimpleGraph.matchingPolynomial_induce_mul_pathTree`) backwards. Deleting the root of `T` leaves
the path trees of `G - u` at the neighbours of `u`
(`SimpleGraph.matchingPolynomial_induce_compl_pathTreeRoot`). When `G - u` is a tree, each of
them is a copy of `G - u` (`SimpleGraph.IsTree.pathTreeIso`). Cancelling the monic factor
`μ(G - u)` then gives `μ(T)`. The matching polynomials of the graphs `G` and `G - u` themselves
are those of `TauCeti.Examples.MatchingPolynomial`.

* **The triangle.** `μ(T) = x⁵ - 4x³ + 3x = (x³ - 3x)(x² - 1)`, so `T` has `5` vertices: from a
  vertex `a`, the paths `a`, `ab`, `ac`, `abc` and `acb`.
* **The `4`-cycle.** `μ(T) = x⁷ - 6x⁵ + 10x³ - 4x = (x⁴ - 4x² + 2)(x³ - 2x)`, with `7` vertices.
* **`K₄`.** Deleting a vertex leaves a triangle, whose path trees are computed first. The
  quotient `μ(T) / μ(K₄)` is `x¹² - 9x¹⁰ + 30x⁸ - 46x⁶ + 33x⁴ - 9x²`, and `T` has `16` vertices.
* **A disconnected graph.** For one edge and an isolated vertex `u`, the path tree at `u` is a
  single vertex, with `μ(T) = x`, which `μ(G) = x³ - x` does not divide: Godsil's divisibility
  theorem needs connectedness, while his identity `(x² - 1) x = (x³ - x) · 1` still holds.

The number of vertices of `T`, that is of paths of `G` starting at `u`, is the degree of `μ(T)`
(`SimpleGraph.natDegree_matchingPolynomial`).

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, Theorem 2.2.
* D. A. Spielman, *Spectral Graph Theory*, Lecture 26 (2018), §26.5.
-/

public section

open Finset Polynomial SimpleGraph TauCeti.Examples.MatchingPolynomial

namespace TauCeti.Examples.PathTree

variable {V : Type*}

/-- Godsil's identity solved for `μ(T)`: if `μ(G - u) q = μ(G) ∏_(w ~ u) μ(T(G - u, w))`, then
`μ(T) = q`, by cancelling the monic factor `μ(G - u)`. -/
private theorem matchingPolynomial_pathTree_eq_of_mul_eq [Finite V] {G : SimpleGraph V} {u : V}
    [Fintype (G.neighborSet u)] {q : ℤ[X]}
    (h : (G.induce ({u}ᶜ : Set V)).matchingPolynomial * q =
      G.matchingPolynomial * ∏ w : G.neighborSet u, ((G.induce ({u}ᶜ : Set V)).pathTree
        ⟨w, G.neighborSet_subset_compl u w.property⟩).matchingPolynomial) :
    (G.pathTree u).matchingPolynomial = q := by
  refine mul_left_cancel₀ (G.induce ({u}ᶜ : Set V)).monic_matchingPolynomial.ne_zero ?_
  rw [G.matchingPolynomial_induce_mul_pathTree u, matchingPolynomial_induce_compl_pathTreeRoot, h]

/-- When `G - u` is a tree, each path tree of `G - u` is a copy of `G - u`, so the product of the
matching polynomials of the path trees of `G - u` at the neighbours of `u` is
`μ(G - u) ^ deg u`. -/
private theorem prod_matchingPolynomial_pathTree_of_isTree {G : SimpleGraph V} {u : V}
    [Fintype (G.neighborSet u)] (htree : (G.induce ({u}ᶜ : Set V)).IsTree) :
    ∏ w : G.neighborSet u, ((G.induce ({u}ᶜ : Set V)).pathTree
        ⟨w, G.neighborSet_subset_compl u w.property⟩).matchingPolynomial =
      (G.induce ({u}ᶜ : Set V)).matchingPolynomial ^ G.degree u := by
  rw [Finset.prod_congr rfl fun w _ ↦ matchingPolynomial_congr (htree.pathTreeIso _), prod_const,
    card_univ, card_neighborSet_eq_degree]

/-- **The triangle.** The path tree of `K₃` at any vertex has matching polynomial
`x⁵ - 4x³ + 3x`. -/
theorem matchingPolynomial_pathTree_top_of_card_eq_three (hV : Nat.card V = 3) (u : V) :
    ((⊤ : SimpleGraph V).pathTree u).matchingPolynomial = X ^ 5 - 4 * X ^ 3 + 3 * X := by
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite V
  have hcard : Nat.card ({u}ᶜ : Set V) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, hV]
  -- Deleting `u` leaves a single edge, a tree with matching polynomial `x² - 1`.
  have hdel : ((⊤ : SimpleGraph V).induce ({u}ᶜ : Set V)).matchingPolynomial = X ^ 2 - 1 := by
    rw [induce_top, matchingPolynomial_congr (Iso.completeGraph (Finite.equivFinOfCardEq hcard)),
      matchingPolynomial_top_fin_two]
  have htree : ((⊤ : SimpleGraph V).induce ({u}ᶜ : Set V)).IsTree := by
    have : Nonempty ({u}ᶜ : Set V) := Nat.card_pos_iff.1 (by omega) |>.1
    rw [induce_top]
    exact ⟨connected_top,
      IsAcyclic.of_card_le_two (by rw [ENat.card_eq_coe_natCard, hcard, Nat.cast_ofNat])⟩
  refine matchingPolynomial_pathTree_eq_of_mul_eq ?_
  rw [prod_matchingPolynomial_pathTree_of_isTree htree, complete_graph_degree,
    ← Nat.card_eq_fintype_card, hV, hdel,
    matchingPolynomial_congr (Iso.completeGraph (Finite.equivFinOfCardEq hV)),
    matchingPolynomial_top_fin_three]
  ring

/-- **`K₄`.** The path tree of `K₄` at any vertex has matching polynomial
`μ(K₄) (x¹² - 9x¹⁰ + 30x⁸ - 46x⁶ + 33x⁴ - 9x²)`, with `μ(K₄) = x⁴ - 6x² + 3`. -/
theorem matchingPolynomial_pathTree_top_of_card_eq_four (hV : Nat.card V = 4) (u : V) :
    ((⊤ : SimpleGraph V).pathTree u).matchingPolynomial =
      (X ^ 4 - 6 * X ^ 2 + 3) *
        (X ^ 12 - 9 * X ^ 10 + 30 * X ^ 8 - 46 * X ^ 6 + 33 * X ^ 4 - 9 * X ^ 2) := by
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite V
  have hcard : Nat.card ({u}ᶜ : Set V) = 3 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, hV]
  -- Deleting `u` leaves a triangle, whose path trees are computed above.
  have hdel : ((⊤ : SimpleGraph V).induce ({u}ᶜ : Set V)).matchingPolynomial = X ^ 3 - 3 * X := by
    rw [induce_top, matchingPolynomial_congr (Iso.completeGraph (Finite.equivFinOfCardEq hcard)),
      matchingPolynomial_top_fin_three]
  have hbranch (w : ({u}ᶜ : Set V)) :
      (((⊤ : SimpleGraph V).induce ({u}ᶜ : Set V)).pathTree w).matchingPolynomial =
        X ^ 5 - 4 * X ^ 3 + 3 * X := by
    rw [induce_top]
    exact matchingPolynomial_pathTree_top_of_card_eq_three hcard w
  refine matchingPolynomial_pathTree_eq_of_mul_eq ?_
  rw [Finset.prod_congr rfl fun w _ ↦ hbranch _, prod_const, card_univ,
    card_neighborSet_eq_degree, complete_graph_degree, ← Nat.card_eq_fintype_card, hV, hdel,
    matchingPolynomial_congr (Iso.completeGraph (Finite.equivFinOfCardEq hV)),
    matchingPolynomial_top_fin_four]
  ring

/-- **The `4`-cycle.** The path tree of the `4`-cycle at a vertex has matching polynomial
`x⁷ - 6x⁵ + 10x³ - 4x`. -/
theorem matchingPolynomial_pathTree_cycleGraph_four :
    ((cycleGraph 4).pathTree 0).matchingPolynomial = X ^ 7 - 6 * X ^ 5 + 10 * X ^ 3 - 4 * X := by
  -- Deleting `0` leaves the path `1 2 3`, a tree with matching polynomial `x³ - 2x`.
  let e : pathGraph 3 ≃g (cycleGraph 4).induce ({0}ᶜ : Set (Fin 4)) :=
    { toEquiv := (finSuccAboveEquiv 0).trans
        (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff.symm)
      map_rel_iff' := by decide }
  have hdel : ((cycleGraph 4).induce ({0}ᶜ : Set (Fin 4))).matchingPolynomial = X ^ 3 - 2 * X := by
    rw [← matchingPolynomial_congr e, matchingPolynomial_pathGraph_three]
  have htree := e.isTree_iff.1 (isTree_pathGraph_add_one 2)
  refine matchingPolynomial_pathTree_eq_of_mul_eq ?_
  rw [prod_matchingPolynomial_pathTree_of_isTree htree, cycleGraph_degree_three_le, hdel,
    matchingPolynomial_cycleGraph_four]
  ring

/-- The graph on the vertices `0, 1, 2` whose only edge is `01`, so that `2` is isolated. -/
@[expose] def edgeAndIsolated : SimpleGraph (Fin 3) := fromRel fun i j ↦ i = 0 ∧ j = 1

/-- Adjacency in `edgeAndIsolated` is decidable. -/
instance : DecidableRel edgeAndIsolated.Adj := fun i j ↦ by unfold edgeAndIsolated; infer_instance

/-- The vertex `2` is isolated in `edgeAndIsolated`. -/
theorem isIsolated_edgeAndIsolated : edgeAndIsolated.IsIsolated 2 := by
  unfold IsIsolated
  decide

/-- **A disconnected graph.** The path tree of `edgeAndIsolated` at its isolated vertex `2` is a
single vertex, with matching polynomial `x`. Godsil's identity reads `(x² - 1) x = (x³ - x) · 1`
here, and `μ(G) = x³ - x` does not divide `μ(T) = x`. -/
theorem matchingPolynomial_pathTree_edgeAndIsolated :
    (edgeAndIsolated.pathTree 2).matchingPolynomial = X := by
  have : IsEmpty (edgeAndIsolated.neighborSet 2) :=
    ⟨fun w ↦ isIsolated_edgeAndIsolated w w.property⟩
  have hdel : (edgeAndIsolated.induce ({2}ᶜ : Set (Fin 3))).matchingPolynomial = X ^ 2 - 1 := by
    rw [matchingPolynomial_eq_sum_getD _ 2 (Nat.card_eq_fintype_card.trans (by decide)) [1, 1]
      (by rw [map_range_matchingCount]; decide +kernel)]
    simp [sum_range_succ, sub_eq_add_neg]
  have hG : edgeAndIsolated.matchingPolynomial = X ^ 3 - X := by
    rw [matchingPolynomial_eq_sum_getD _ 3 (by simp) [1, 1]
      (by rw [map_range_matchingCount]; decide +kernel)]
    simp [sum_range_succ, sub_eq_add_neg]
  refine matchingPolynomial_pathTree_eq_of_mul_eq ?_
  rw [univ_eq_empty, prod_empty, hdel, hG]
  ring

/-! ### Quotients and numbers of paths

The number of vertices of a path tree, the number of paths starting at the root vertex, is the
degree of its matching polynomial. -/

-- `μ(T) = μ(K₃) (x² - 1)` for the triangle on `Fin 3`.
example : ((⊤ : SimpleGraph (Fin 3)).pathTree 0).matchingPolynomial =
    (⊤ : SimpleGraph (Fin 3)).matchingPolynomial * (X ^ 2 - 1) := by
  rw [matchingPolynomial_pathTree_top_of_card_eq_three (by simp), matchingPolynomial_top_fin_three]
  ring

-- The triangle has five paths from a vertex `a`: `a`, `ab`, `ac`, `abc` and `acb`.
example : Nat.card (Σ w, (⊤ : SimpleGraph (Fin 3)).Path 0 w) = 5 := by
  rw [← natDegree_matchingPolynomial, matchingPolynomial_pathTree_top_of_card_eq_three (by simp)]
  compute_degree!

-- `μ(T) = μ(C₄) (x³ - 2x)` for the `4`-cycle.
example : ((cycleGraph 4).pathTree 0).matchingPolynomial =
    (cycleGraph 4).matchingPolynomial * (X ^ 3 - 2 * X) := by
  rw [matchingPolynomial_pathTree_cycleGraph_four, matchingPolynomial_cycleGraph_four]
  ring

-- The `4`-cycle has seven paths from a vertex.
example : Nat.card (Σ w, (cycleGraph 4).Path 0 w) = 7 := by
  rw [← natDegree_matchingPolynomial, matchingPolynomial_pathTree_cycleGraph_four]
  compute_degree!

-- `μ(T) = μ(K₄) q` for `K₄` on `Fin 4`, with the quotient `q` of degree `12`.
example : ((⊤ : SimpleGraph (Fin 4)).pathTree 0).matchingPolynomial =
    (⊤ : SimpleGraph (Fin 4)).matchingPolynomial *
      (X ^ 12 - 9 * X ^ 10 + 30 * X ^ 8 - 46 * X ^ 6 + 33 * X ^ 4 - 9 * X ^ 2) := by
  rw [matchingPolynomial_pathTree_top_of_card_eq_four (by simp), matchingPolynomial_top_fin_four]

-- `K₄` has sixteen paths from a vertex: one of length `0`, three of length `1`, and six each of
-- lengths `2` and `3`.
example : Nat.card (Σ w, (⊤ : SimpleGraph (Fin 4)).Path 0 w) = 16 := by
  rw [← natDegree_matchingPolynomial, matchingPolynomial_pathTree_top_of_card_eq_four (by simp)]
  compute_degree!

-- Connectedness is needed for Godsil's divisibility: `μ(G) = x³ - x` does not divide `μ(T) = x`
-- at the isolated vertex of `edgeAndIsolated`, whose path tree has the root as its only vertex.
example : ¬edgeAndIsolated.matchingPolynomial ∣ (edgeAndIsolated.pathTree 2).matchingPolynomial ∧
    Nat.card (Σ w, edgeAndIsolated.Path 2 w) = 1 := by
  refine ⟨isIsolated_edgeAndIsolated.not_matchingPolynomial_dvd_pathTree, ?_⟩
  rw [← natDegree_matchingPolynomial, matchingPolynomial_pathTree_edgeAndIsolated, natDegree_X]

end TauCeti.Examples.PathTree
