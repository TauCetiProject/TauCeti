/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Forest
public import TauCeti.Combinatorics.SimpleGraph.Spectrum.Petersen
public import TauCeti.Examples.Combinatorics.SimpleGraph.Matching.Polynomial

/-!
# Characteristic polynomials against matching polynomials of small graphs

The characteristic polynomial `det(xI - A)` of the adjacency matrix of the graphs below, compared
with their matching polynomials `μ(G, x)` from
`TauCeti.Examples.Combinatorics.SimpleGraph.Matching.Polynomial`. They illustrate the two theorems
relating the two polynomials: the Godsil–Gutman theorem
`SimpleGraph.sum_charpoly_signedAdjMatrix`, that the characteristic polynomials of the `2^|E|`
signed adjacency matrices average to `μ(G)`, and the forest theorem
`SimpleGraph.charpoly_adjMatrix_eq_matchingPolynomial_iff`, that `det(xI - A) = μ(G)` exactly for
forests.

* **The triangle and its eight signings.** A signing `s` of the triangle with sign product
  `ε = s₀₁ s₀₂ s₁₂` has characteristic polynomial `x³ - 3x - 2ε`. Since `ε` is `1` for four of the
  eight signings and `-1` for the other four, the characteristic polynomials average to
  `x³ - 3x = μ`, while the unsigned matrix, `ε = 1`, gives `x³ - 3x - 2`.
* **Graphs without edges** have exactly one signing, and both sides are `xⁿ`.
* **Graphs with a cycle.** The `4`-cycle has `det(xI - A) = x⁴ - 4x²` and `μ = x⁴ - 4x² + 2`; `K₄`
  has `det(xI - A) = x⁴ - 6x² - 8x - 3` and `μ = x⁴ - 6x² + 3`.
* **Forests.** The path on four vertices and the star `K_(1,3)` have `det(xI - A) = μ`, namely
  `x⁴ - 3x² + 1` and `x⁴ - 3x²`.
* **The Petersen graph** has `det(xI - A) = (x - 3)(x - 1)⁵(x + 2)⁴`, by its adjacency spectrum
  `TauCeti.adjSpectrum_petersenGraph`. Expanded, this agrees with
  `μ = x¹⁰ - 15x⁸ + 75x⁶ - 145x⁴ + 90x² - 6` in the coefficients of `x¹⁰, …, x⁶` and differs from
  it in every coefficient of `x⁵, …, x⁰`, beginning with `-24x⁵`.

In the four graphs on `n` vertices with a cycle, the triangle, the `4`-cycle, `K₄` and the Petersen
graph, the first coefficient of `det(xI - A) - μ` that is not zero sits at `x^(n - g)`, where `g` is
the length of a shortest cycle, and equals `-2c`, where `c` is the number of cycles of length `g`:
`c = 1` for the triangle (`g = 3`) and for the `4`-cycle (`g = 4`), `c = 4` triangles in `K₄`
(`g = 3`) and `c = 12` pentagons in the Petersen graph (`g = 5`).

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, §1, p. 2 (the
  forest theorem).
* D. A. Spielman, *Spectral Graph Theory*, Lecture 26 (2018), Lemma 26.3.1 (the signed average)
  and Theorem 26.3.2 (trees).
* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan graphs
  of all degrees*, Ann. of Math. 182 (2015), Theorem 3.6 (the signed average).
-/

public section

open Finset Matrix Polynomial SimpleGraph TauCeti

namespace TauCeti.Examples.MatchingPolynomial

/-! ### The triangle and its signings -/

/-- The three edges of the triangle. -/
private theorem univ_edgeSet_top_fin_three :
    (univ : Finset (⊤ : SimpleGraph (Fin 3)).edgeSet) =
      {⟨s(0, 1), by simp⟩, ⟨s(0, 2), by simp⟩, ⟨s(1, 2), by simp⟩} := by
  decide

/-- A signing `s` of the triangle with sign product `ε = ∏ₑ s e` has characteristic polynomial
`x³ - 3x - 2ε`. -/
theorem charpoly_signedAdjMatrix_top_fin_three (s : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℤˣ) :
    ((⊤ : SimpleGraph (Fin 3)).signedAdjMatrix s).charpoly =
      X ^ 3 - 3 * X - C (2 * ∏ e, (s e : ℤ)) := by
  rw [univ_edgeSet_top_fin_three, prod_insert (by decide), prod_insert (by decide),
    prod_singleton]
  have h10 : (s(1, 0) : Sym2 (Fin 3)) = s(0, 1) := Sym2.eq_swap
  have h20 : (s(2, 0) : Sym2 (Fin 3)) = s(0, 2) := Sym2.eq_swap
  have h21 : (s(2, 1) : Sym2 (Fin 3)) = s(1, 2) := Sym2.eq_swap
  -- Every sign squares to `1`.
  have hsq (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) : ((s e : ℤ) : ℤ[X]) * (s e : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  rw [charpoly, det_fin_three]
  simp [h10, h20, h21]
  linear_combination (-X) * hsq ⟨s(0, 1), by simp⟩ - X * hsq ⟨s(0, 2), by simp⟩ -
    X * hsq ⟨s(1, 2), by simp⟩

/-- The characteristic polynomial of the adjacency matrix of the triangle is `x³ - 3x - 2`. -/
theorem charpoly_adjMatrix_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly = X ^ 3 - 3 * X - 2 := by
  rw [← signedAdjMatrix_one, charpoly_signedAdjMatrix_top_fin_three]
  simp

-- The eight signings average to `x³ - 3x`: the sign products sum to `∏ₑ (1 + (-1)) = 0`.
example : ∑ s : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℤˣ,
    ((⊤ : SimpleGraph (Fin 3)).signedAdjMatrix s).charpoly = 8 * (X ^ 3 - 3 * X) := by
  have hε : ∑ s : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℤˣ, ∏ e, (s e : ℤ) = 0 := by
    rw [← Fintype.prod_sum fun _ (u : ℤˣ) ↦ (u : ℤ)]
    exact prod_eq_zero (i := ⟨s(0, 1), by simp⟩) (mem_univ _) (by decide)
  have hcard : Fintype.card ((⊤ : SimpleGraph (Fin 3)).edgeSet → ℤˣ) = 8 := by
    rw [Fintype.card_fun, Fintype.card_units_int, ← Finset.card_univ,
      univ_edgeSet_top_fin_three]
    decide
  simp_rw [charpoly_signedAdjMatrix_top_fin_three]
  rw [sum_sub_distrib, ← map_sum, ← mul_sum, hε, mul_zero, map_zero, sub_zero, sum_const,
    card_univ, hcard, nsmul_eq_mul]
  norm_num

-- The same sum from the Godsil–Gutman theorem, with `|E| = 3` and `μ = x³ - 3x`.
example : ∑ s : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℤˣ,
    ((⊤ : SimpleGraph (Fin 3)).signedAdjMatrix s).charpoly = 8 * (X ^ 3 - 3 * X) := by
  rw [sum_charpoly_signedAdjMatrix, matchingPolynomial_top_fin_three, ← Finset.card_univ,
    univ_edgeSet_top_fin_three]
  norm_num

-- Without the signs the triangle is not a forest, and `det(xI - A) ≠ μ`.
example : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly ≠
    (⊤ : SimpleGraph (Fin 3)).matchingPolynomial := by
  rw [charpoly_adjMatrix_top_fin_three, matchingPolynomial_top_fin_three, Ne, sub_eq_self]
  exact two_ne_zero

/-! ### Graphs without edges -/

-- A graph without edges has a single signing.
example {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype.card ((⊥ : SimpleGraph V).edgeSet → ℤˣ) = 1 := by
  simp

-- Its signed adjacency matrix and its matching polynomial both give `xⁿ`.
example {V : Type*} [Fintype V] [DecidableEq V] (s : (⊥ : SimpleGraph V).edgeSet → ℤˣ) :
    ((⊥ : SimpleGraph V).signedAdjMatrix s).charpoly = X ^ Fintype.card V ∧
      (⊥ : SimpleGraph V).matchingPolynomial = X ^ Fintype.card V := by
  have h0 : (⊥ : SimpleGraph V).signedAdjMatrix s = 0 := by
    ext i j
    exact signedAdjMatrix_apply_of_not_adj s (bot_adj i j).1
  rw [h0, charpoly_zero, matchingPolynomial_bot, Nat.card_eq_fintype_card]
  exact ⟨rfl, rfl⟩

/-! ### Graphs with a cycle -/

/-- The adjacency matrix of the `4`-cycle `0 - 1 - 2 - 3 - 0`. -/
private theorem adjMatrix_cycleGraph_four :
    (cycleGraph 4).adjMatrix ℤ = !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The characteristic polynomial of the adjacency matrix of the `4`-cycle is `x⁴ - 4x²`. -/
theorem charpoly_adjMatrix_cycleGraph_four :
    ((cycleGraph 4).adjMatrix ℤ).charpoly = X ^ 4 - 4 * X ^ 2 := by
  rw [adjMatrix_cycleGraph_four, charpoly, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  ring

-- The two polynomials of the `4`-cycle differ in the constant coefficient, by `-2`: the
-- `4`-cycle has one cycle of length `4`.
example : ((cycleGraph 4).adjMatrix ℤ).charpoly = (cycleGraph 4).matchingPolynomial - 2 := by
  rw [charpoly_adjMatrix_cycleGraph_four, matchingPolynomial_cycleGraph_four]
  ring

/-- The adjacency matrix of `K₄`. -/
private theorem adjMatrix_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).adjMatrix ℤ =
      !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The characteristic polynomial of the adjacency matrix of `K₄` is `x⁴ - 6x² - 8x - 3`. -/
theorem charpoly_adjMatrix_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℤ).charpoly = X ^ 4 - 6 * X ^ 2 - 8 * X - 3 := by
  rw [adjMatrix_top_fin_four, charpoly, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  ring

-- The two polynomials of `K₄` differ from the coefficient of `x` on, which is `-8` against `0`:
-- `K₄` has four triangles.
example : ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℤ).charpoly =
    (⊤ : SimpleGraph (Fin 4)).matchingPolynomial - (8 * X + 6) := by
  rw [charpoly_adjMatrix_top_fin_four, matchingPolynomial_top_fin_four]
  ring

/-! ### Forests -/

-- The path on four vertices is a forest, so `det(xI - A) = μ = x⁴ - 3x² + 1`.
example : ((pathGraph 4).adjMatrix ℤ).charpoly = X ^ 4 - 3 * X ^ 2 + 1 := by
  rw [(isAcyclic_pathGraph 4).charpoly_adjMatrix_eq_matchingPolynomial,
    matchingPolynomial_pathGraph_four]

-- The star `K_(1,3)` is a forest, so `det(xI - A) = μ = x⁴ - 3x²`.
example : ((starGraph (0 : Fin 4)).adjMatrix ℤ).charpoly = X ^ 4 - 3 * X ^ 2 := by
  rw [(isTree_starGraph 0).isAcyclic.charpoly_adjMatrix_eq_matchingPolynomial,
    matchingPolynomial_starGraph_fin_four]

/-! ### The Petersen graph -/

/-- The characteristic polynomial of the adjacency matrix of the Petersen graph is
`(x - 3)(x - 1)⁵(x + 2)⁴`, read off its adjacency spectrum `3, 1⁵, (-2)⁴`. -/
theorem charpoly_adjMatrix_petersenGraph :
    (petersenGraph.adjMatrix ℤ).charpoly = (X - 3) * (X - 1) ^ 5 * (X + 2) ^ 4 := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  rw [← charpoly_map, adjMatrix_map, charpoly_adjMatrix_eq_prod, adjSpectrum_petersenGraph]
  simp only [Multiset.map_cons, Multiset.map_add, Multiset.map_replicate, Multiset.prod_cons,
    Multiset.prod_add, Multiset.prod_replicate, map_neg, C_ofNat, map_one]
  simp
  ring

/-- The characteristic polynomial of the adjacency matrix of the Petersen graph minus its matching
polynomial is `-24x⁵ - 20x⁴ + 120x³ + 30x² - 160x + 54`. -/
theorem charpoly_adjMatrix_sub_matchingPolynomial_petersenGraph :
    (petersenGraph.adjMatrix ℤ).charpoly - petersenGraph.matchingPolynomial =
      -24 * X ^ 5 - 20 * X ^ 4 + 120 * X ^ 3 + 30 * X ^ 2 - 160 * X + 54 := by
  rw [charpoly_adjMatrix_petersenGraph, matchingPolynomial_petersenGraph]
  ring

-- Expanded, `det(xI - A) = x¹⁰ - 15x⁸ + 75x⁶ - 24x⁵ - 165x⁴ + 120x³ + 120x² - 160x + 48`.
example : (petersenGraph.adjMatrix ℤ).charpoly = X ^ 10 - 15 * X ^ 8 + 75 * X ^ 6 - 24 * X ^ 5 -
    165 * X ^ 4 + 120 * X ^ 3 + 120 * X ^ 2 - 160 * X + 48 := by
  rw [charpoly_adjMatrix_petersenGraph]
  ring

-- The two polynomials of the Petersen graph agree exactly in the coefficients of `x¹⁰, …, x⁶`.
example (k : ℕ) : (petersenGraph.adjMatrix ℤ).charpoly.coeff k =
    petersenGraph.matchingPolynomial.coeff k ↔ 6 ≤ k := by
  rw [← sub_eq_zero, ← coeff_sub, charpoly_adjMatrix_sub_matchingPolynomial_petersenGraph]
  rcases lt_or_ge k 6 with hk | hk
  · interval_cases k <;> simp [coeff_X]
  · simp [coeff_X, coeff_X_pow, hk, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega]

end TauCeti.Examples.MatchingPolynomial
