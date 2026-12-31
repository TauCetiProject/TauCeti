/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Roots
public import TauCeti.Examples.Combinatorics.SimpleGraph.Matching.Polynomial

import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# Roots of the matching polynomials of small graphs

The real roots of the matching polynomials `μ(G, x)` of a few small graphs, illustrating the
theorems of Heilmann and Lieb: real-rootedness, interlacing under vertex deletion
(`SimpleGraph.interlaces_sortedRoots_matchingPolynomial_induce_compl_singleton`), and the bound
`2√(d - 1)` on the roots when every degree is at most `d ≥ 2`
(`SimpleGraph.norm_le_of_isRoot_matchingPolynomial`). Roots are listed with multiplicity in
nonincreasing order, as `Polynomial.sortedRoots`; each list is found by factoring `μ` into linear
factors (`Polynomial.sortedRoots_list_prod_X_sub_C`), and each interlacing is checked on the lists
directly rather than read off the general theorem.

* **The path `a b c`.** `μ = x³ - 2x` has roots `√2, 0, -√2`. Deleting the middle vertex leaves
  `x²`, with roots `0, 0`; deleting an end leaves `x² - 1`, with roots `1, -1`. Both lists
  interlace the first.
* **Three disjoint edges.** `μ = (x² - 1)³` has roots `1, 1, 1, -1, -1, -1`, and deleting a vertex
  leaves `x (x² - 1)²`, with roots `1, 1, 0, -1, -1`. These interlace with equalities, so the
  inequalities of interlacing cannot be made strict.
* **`K₄`.** `μ = x⁴ - 6x² + 3` has roots `±√(3 ± √6)`, approximately `±2.334` and `±0.742`.
* **The root bound.** `K₄` has every degree `3` and largest root `√(3 + √6) ≤ 2√2 ≈ 2.828`. The
  Petersen graph, also with every degree `3`, has largest root between `2.63` and `2√2`. Paths and
  cycles have every degree at most `2`, so all their roots have norm at most `2`; the `5`-cycle
  has roots `±√((5 ± √5)/2)` and `0`, the largest approximately `1.902`.
* **The case `d = 1`.** One edge has every degree at most `1` and the root `1`, while
  `2√(1 - 1) = 0`: the bound needs `d ≥ 2`.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, the remark after
  Theorem 2.2, p. 3.
* A. W. Marcus, D. A. Spielman and N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, arXiv:1304.4132v2, Theorems 3.1 and 3.2, p. 5.
-/

public section

open Finset Polynomial SimpleGraph TauCeti

namespace TauCeti.Examples.MatchingPolynomial

/-- `X² - a = (X - √a)(X + √a)` for `a ≥ 0`. -/
private theorem X_sq_sub_C_eq {a : ℝ} (ha : 0 ≤ a) :
    X ^ 2 - C a = (X - C √a) * (X - C (-√a)) := by
  have h : C √a * C √a = C a := by rw [← C_mul, Real.mul_self_sqrt ha]
  rw [C_neg]
  linear_combination h

/-- `X⁴ - s X² + p = (X² - α)(X² - β)` when `α + β = s` and `α β = p`. -/
private theorem X_pow_four_sub_eq {α β s p : ℝ} (hs : α + β = s) (hp : α * β = p) :
    X ^ 4 - C s * X ^ 2 + C p = (X ^ 2 - C α) * (X ^ 2 - C β) := by
  rw [← hs, ← hp, C_add, C_mul]
  ring

/-! ### Interlacing on the path with three vertices -/

/-- The roots of `μ = x³ - 2x` for the path on three vertices are `√2, 0, -√2`. -/
theorem sortedRoots_matchingPolynomial_pathGraph_three :
    ((pathGraph 3).matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots = [√2, 0, -√2] := by
  have e : (X ^ 3 - 2 * X : ℝ[X]) = X * (X ^ 2 - C 2) := by rw [C_ofNat]; ring
  rw [← sortedRoots_list_prod_X_sub_C (l := [√2, 0, -√2]) (by simp [Real.sqrt_nonneg]),
    matchingPolynomial_pathGraph_three]
  congr 1
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
    Polynomial.map_ofNat, e, X_sq_sub_C_eq zero_le_two]
  simp
  ring

/-- Deleting the middle vertex of the path on three vertices leaves `μ = x²`, with roots
`0, 0`. -/
theorem sortedRoots_matchingPolynomial_pathGraph_three_induce_compl_one :
    (((pathGraph 3).induce ({1}ᶜ : Set (Fin 3))).matchingPolynomial.map
      (Int.castRingHom ℝ)).sortedRoots = [0, 0] := by
  have : ((pathGraph 3).induce ({1}ᶜ : Set (Fin 3))).matchingPolynomial = X ^ 2 := by
    rw [matchingPolynomial_eq_sum_getD _ 2 (Nat.card_eq_fintype_card.trans (by decide)) [1, 0]
      (by rw [map_range_matchingCount]; decide +kernel)]
    simp [sum_range_succ]
  rw [this, ← sortedRoots_list_prod_X_sub_C (l := [0, 0]) (by simp)]
  simp [sq]

/-- Deleting an end of the path on three vertices leaves `μ = x² - 1`, with roots `1, -1`. -/
theorem sortedRoots_matchingPolynomial_pathGraph_three_induce_compl_zero :
    (((pathGraph 3).induce ({0}ᶜ : Set (Fin 3))).matchingPolynomial.map
      (Int.castRingHom ℝ)).sortedRoots = [1, -1] := by
  have : ((pathGraph 3).induce ({0}ᶜ : Set (Fin 3))).matchingPolynomial = X ^ 2 - 1 := by
    rw [matchingPolynomial_eq_sum_getD _ 2 (Nat.card_eq_fintype_card.trans (by decide)) [1, 1]
      (by rw [map_range_matchingCount]; decide +kernel)]
    simp [sum_range_succ, sub_eq_add_neg]
  rw [this, ← sortedRoots_list_prod_X_sub_C (l := [1, -1]) (by norm_num)]
  congr 1
  simp
  ring

-- Deleting the middle vertex: `√2 ≥ 0 ≥ 0` and `0 ≥ 0 ≥ -√2`.
example : Interlaces
    (((pathGraph 3).induce ({1}ᶜ : Set (Fin 3))).matchingPolynomial.map
      (Int.castRingHom ℝ)).sortedRoots.get
    ((pathGraph 3).matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots.get := by
  rw [sortedRoots_matchingPolynomial_pathGraph_three_induce_compl_one,
    sortedRoots_matchingPolynomial_pathGraph_three]
  simp [Fin.forall_fin_two, Real.sqrt_nonneg]

-- Deleting an end: `√2 ≥ 1 ≥ 0` and `0 ≥ -1 ≥ -√2`.
example : Interlaces
    (((pathGraph 3).induce ({0}ᶜ : Set (Fin 3))).matchingPolynomial.map
      (Int.castRingHom ℝ)).sortedRoots.get
    ((pathGraph 3).matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots.get := by
  rw [sortedRoots_matchingPolynomial_pathGraph_three_induce_compl_zero,
    sortedRoots_matchingPolynomial_pathGraph_three]
  have h : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  simp [Fin.forall_fin_two, h]

/-! ### Interlacing with equalities: three disjoint edges -/

/-- Three disjoint edges have `μ = (x² - 1)³`, with roots `1, 1, 1, -1, -1, -1`. -/
theorem sortedRoots_matchingPolynomial_sum_sum_top_fin_two :
    (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) ⊕g
      (⊤ : SimpleGraph (Fin 2))).matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots =
      [1, 1, 1, -1, -1, -1] := by
  rw [← sortedRoots_list_prod_X_sub_C (l := [1, 1, 1, -1, -1, -1]) (by norm_num),
    matchingPolynomial_sum, matchingPolynomial_sum, matchingPolynomial_top_fin_two]
  congr 1
  simp
  ring

/-- Deleting a vertex of three disjoint edges leaves `μ = x (x² - 1)²`, with roots
`1, 1, 0, -1, -1`. -/
theorem sortedRoots_matchingPolynomial_sum_sum_top_fin_two_induce_compl_inl_inl_zero :
    ((((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) ⊕g
      (⊤ : SimpleGraph (Fin 2))).induce {.inl (.inl 0)}ᶜ).matchingPolynomial.map
      (Int.castRingHom ℝ)).sortedRoots = [1, 1, 0, -1, -1] := by
  have : (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) ⊕g
      (⊤ : SimpleGraph (Fin 2))).induce {.inl (.inl 0)}ᶜ).matchingPolynomial =
      X ^ 5 - 2 * X ^ 3 + X := by
    rw [matchingPolynomial_eq_sum_getD _ 5 (Nat.card_eq_fintype_card.trans (by decide)) [1, 2, 1]
      (by rw [map_range_matchingCount]; decide +kernel)]
    simp [sum_range_succ]
    ring
  rw [this, ← sortedRoots_list_prod_X_sub_C (l := [1, 1, 0, -1, -1]) (by norm_num)]
  congr 1
  simp
  ring

-- The roots `1, 1, 0, -1, -1` interlace `1, 1, 1, -1, -1, -1`.
example : Interlaces
    ((((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) ⊕g
      (⊤ : SimpleGraph (Fin 2))).induce {.inl (.inl 0)}ᶜ).matchingPolynomial.map
      (Int.castRingHom ℝ)).sortedRoots.get
    (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) ⊕g
      (⊤ : SimpleGraph (Fin 2))).matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots.get := by
  rw [sortedRoots_matchingPolynomial_sum_sum_top_fin_two_induce_compl_inl_inl_zero,
    sortedRoots_matchingPolynomial_sum_sum_top_fin_two]
  simp [Fin.forall_fin_succ]

-- The interlacing is not strict: the largest roots of the two lists are both `1`.
example : ¬∀ i : Fin 5, [(1 : ℝ), 1, 1, -1, -1, -1].get i.succ < [(1 : ℝ), 1, 0, -1, -1].get i ∧
    [(1 : ℝ), 1, 0, -1, -1].get i < [(1 : ℝ), 1, 1, -1, -1, -1].get i.castSucc :=
  fun h ↦ by simpa using (h 0).2

/-! ### The roots of `K₄` -/

/-- The roots of `μ(K₄) = x⁴ - 6x² + 3` are `±√(3 ± √6)`. -/
theorem sortedRoots_matchingPolynomial_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots =
      [√(3 + √6), √(3 - √6), -√(3 - √6), -√(3 + √6)] := by
  have h6 : √6 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h6' : 0 ≤ √6 := Real.sqrt_nonneg 6
  have hs : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have e : (X ^ 4 - 6 * X ^ 2 + 3 : ℝ[X]) = (X ^ 2 - C (3 + √6)) * (X ^ 2 - C (3 - √6)) := by
    rw [← X_pow_four_sub_eq (s := 6) (p := 3) (by ring) (by linear_combination -hs)]
    simp [C_ofNat]
  have hle : √(3 - √6) ≤ √(3 + √6) := Real.sqrt_le_sqrt (by linarith)
  have h0 : 0 ≤ √(3 - √6) := Real.sqrt_nonneg _
  rw [← sortedRoots_list_prod_X_sub_C (l := [√(3 + √6), √(3 - √6), -√(3 - √6), -√(3 + √6)])
      (List.isChain_iff_pairwise.1 (by simp [hle, h0])),
    matchingPolynomial_top_fin_four]
  congr 1
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
    Polynomial.map_ofNat]
  rw [e, X_sq_sub_C_eq (by linarith), X_sq_sub_C_eq (by linarith)]
  simp
  ring

-- Numerically, `√(3 + √6) ≈ 2.334` and `√(3 - √6) ≈ 0.742`.
example : 2.33 < √(3 + √6) ∧ √(3 + √6) < 2.34 ∧ 0.74 < √(3 - √6) ∧ √(3 - √6) < 0.75 := by
  have h₁ : 2.4375 < √6 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h₂ : √6 < 2.4524 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨(Real.lt_sqrt (by norm_num)).2 ?_, (Real.sqrt_lt' (by norm_num)).2 ?_,
    (Real.lt_sqrt (by norm_num)).2 ?_, (Real.sqrt_lt' (by norm_num)).2 ?_⟩ <;> nlinarith

/-! ### The root bound -/

-- `K₄` has every degree `3`, and its largest root `√(3 + √6) ≈ 2.334` is at most `2√2 ≈ 2.828`.
example : √(3 + √6) ≤ 2 * √2 := by
  have hx : √(3 + √6) ∈
      ((⊤ : SimpleGraph (Fin 4)).matchingPolynomial.map (Int.castRingHom ℝ)).roots := by
    rw [← mem_sortedRoots, sortedRoots_matchingPolynomial_top_fin_four]
    simp
  have := (⊤ : SimpleGraph (Fin 4)).norm_le_of_isRoot_matchingPolynomial (d := 3) (by norm_num)
    (fun v ↦ Nat.le_of_lt_succ (degree_lt_card_verts v)) (isRoot_of_mem_roots hx)
  rw [Real.norm_eq_abs, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] at this
  exact (le_abs_self _).trans this

/-- The matching polynomial of the Petersen graph has a root between `2.63` and `2.64`. -/
theorem exists_mem_Ioo_isRoot_matchingPolynomial_petersenGraph :
    ∃ x ∈ Set.Ioo (2.63 : ℝ) 2.64,
      (petersenGraph.matchingPolynomial.map (Int.castRingHom ℝ)).IsRoot x := by
  have hp (x : ℝ) : (petersenGraph.matchingPolynomial.map (Int.castRingHom ℝ)).eval x =
      x ^ 10 - 15 * x ^ 8 + 75 * x ^ 6 - 145 * x ^ 4 + 90 * x ^ 2 - 6 := by
    simp [matchingPolynomial_petersenGraph]
  -- The polynomial changes sign between `2.63` and `2.64`.
  exact intermediate_value_Ioo (by norm_num) (Polynomial.continuous _).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ by rw [hp, hp]; norm_num)

/-- The largest root of the matching polynomial of the Petersen graph, approximately `2.6314`,
lies above `2.63` and below the bound `2√2 ≈ 2.828` for graphs with every degree at most `3`. -/
theorem sortedRoots_getD_zero_matchingPolynomial_petersenGraph_mem_Ioc :
    (petersenGraph.matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots.getD 0 0 ∈
      Set.Ioc 2.63 (2 * √2) := by
  obtain ⟨x, hx, hpx⟩ := exists_mem_Ioo_isRoot_matchingPolynomial_petersenGraph
  have hmem := (mem_roots (petersenGraph.monic_matchingPolynomial.map _).ne_zero).2 hpx
  refine ⟨hx.1.trans_le (le_sortedRoots_getD_zero hmem), ?_⟩
  have := petersenGraph.norm_le_of_isRoot_matchingPolynomial (d := 3) (by norm_num)
    (fun v ↦ (petersenGraph_card.2.1.degree_eq v).le)
    (isRoot_of_mem_roots (sortedRoots_getD_zero_mem_roots (fun h ↦ by simp [h] at hmem)))
  rw [Real.norm_eq_abs, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] at this
  exact (le_abs_self _).trans this

/-- Every root of the matching polynomial of a path has norm at most `2`. -/
theorem norm_le_two_of_isRoot_matchingPolynomial_pathGraph {𝕜 : Type*} [NormedField 𝕜] (n : ℕ)
    {x : 𝕜} (hx : ((pathGraph n).matchingPolynomial.map (Int.castRingHom 𝕜)).IsRoot x) :
    ‖x‖ ≤ 2 := by
  have := (pathGraph n).norm_le_of_isRoot_matchingPolynomial (d := 2) le_rfl
    (fun v ↦ by rw [degree_pathGraph]; split_ifs <;> norm_num) hx
  norm_num at this
  exact this

/-- Every root of the matching polynomial of a cycle has norm at most `2`. -/
theorem norm_le_two_of_isRoot_matchingPolynomial_cycleGraph {𝕜 : Type*} [NormedField 𝕜] (n : ℕ)
    {x : 𝕜} (hx : ((cycleGraph n).matchingPolynomial.map (Int.castRingHom 𝕜)).IsRoot x) :
    ‖x‖ ≤ 2 := by
  have hdeg (v : Fin n) : (cycleGraph n).degree v ≤ 2 := by
    match n, v with
    | 1, v => exact (Nat.le_of_lt_succ (degree_lt_card_verts v)).trans (by norm_num)
    | n + 2, v => exact cycleGraph_degree_two_le.trans_le Finset.card_le_two
  have := (cycleGraph n).norm_le_of_isRoot_matchingPolynomial (d := 2) le_rfl hdeg hx
  norm_num at this
  exact this

/-- The roots of `μ = x⁵ - 5x³ + 5x` for the `5`-cycle are `±√((5 ± √5)/2)` and `0`. -/
theorem sortedRoots_matchingPolynomial_cycleGraph_five :
    ((cycleGraph 5).matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots =
      [√((5 + √5) / 2), √((5 - √5) / 2), 0, -√((5 - √5) / 2), -√((5 + √5) / 2)] := by
  have h5 : √5 ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h5' : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hs : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have e : (X ^ 5 - 5 * X ^ 3 + 5 * X : ℝ[X]) =
      X * ((X ^ 2 - C ((5 + √5) / 2)) * (X ^ 2 - C ((5 - √5) / 2))) := by
    rw [← X_pow_four_sub_eq (s := 5) (p := 5) (by ring) (by linear_combination -hs / 4)]
    simp [C_ofNat]
    ring
  have hle : √((5 - √5) / 2) ≤ √((5 + √5) / 2) := Real.sqrt_le_sqrt (by linarith)
  have h0 : 0 ≤ √((5 - √5) / 2) := Real.sqrt_nonneg _
  rw [← sortedRoots_list_prod_X_sub_C
      (l := [√((5 + √5) / 2), √((5 - √5) / 2), 0, -√((5 - √5) / 2), -√((5 + √5) / 2)])
      (List.isChain_iff_pairwise.1 (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hle, h0, by simpa using h0, by simpa using hle⟩)),
    matchingPolynomial_cycleGraph_five]
  congr 1
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
    Polynomial.map_ofNat]
  rw [e, X_sq_sub_C_eq (by linarith), X_sq_sub_C_eq (by linarith)]
  simp
  ring

-- The largest root of the `5`-cycle is `√((5 + √5)/2) ≈ 1.902`, at most `2`.
example : 1.90 < √((5 + √5) / 2) ∧ √((5 + √5) / 2) < 1.91 := by
  have h₁ : 2.22 < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h₂ : √5 < 2.2962 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨(Real.lt_sqrt (by norm_num)).2 ?_, (Real.sqrt_lt' (by norm_num)).2 ?_⟩ <;> nlinarith

/-! ### The case `d = 1` -/

-- The hypothesis `2 ≤ d` is needed: one edge has every degree at most `1` and the root `1`, of
-- norm larger than `2√(1 - 1) = 0`.
example : (∀ v, (⊤ : SimpleGraph (Fin 2)).degree v ≤ 1) ∧
    ((⊤ : SimpleGraph (Fin 2)).matchingPolynomial.map (Int.castRingHom ℝ)).IsRoot 1 ∧
    2 * √(((1 : ℕ) : ℝ) - 1) < ‖(1 : ℝ)‖ := by
  refine ⟨fun v ↦ Nat.le_of_lt_succ (degree_lt_card_verts v), ?_, by simp⟩
  simp [matchingPolynomial_top_fin_two]

end TauCeti.Examples.MatchingPolynomial
