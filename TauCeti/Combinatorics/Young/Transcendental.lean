/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Basic
public import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.Diagram

/-!
# Young diagrams determined by sums of powers of a transcendental element

Let `q` be transcendental over a ring `S`. A sum `∑_i q^{a_i}` of powers of `q` is the evaluation at
`q` of the polynomial `∑_i X^{a_i}`, so it determines that polynomial, whose coefficients count the
exponents. Applied to the row lengths or to the beta-numbers of a Young diagram with at most `r`
rows, this shows that the diagram is determined by the sum of the powers of `q` with these
exponents.

Specializing a generic parameter `q` this way separates the eigenvalues of Macdonald's difference
operators on the Schur and monomial symmetric polynomials.

## Main results

* `YoungDiagram.eq_of_sum_pow_betaNumber_eq`: the sum `∑_{i < r} q^{β_i}` of the powers with the
  beta-numbers `β_i = μ_i + r - 1 - i` as exponents determines a diagram `μ` with at most `r` rows.
* `YoungDiagram.eq_of_sum_pow_rowLen_eq`: in characteristic zero, the sum `∑_{i < r} q^{μ_i}`
  determines a diagram `μ` with at most `r` rows.
-/

public section

open Finset

namespace YoungDiagram

variable {S k : Type*} [CommRing S] [CommRing k] [Algebra S k] {q : k} {μ ν : YoungDiagram}
  {r : ℕ}

/-- For `q` transcendental, the sum of the `q^{β_i}` over the beta-numbers `β_i` of a diagram with
at most `r` rows determines the diagram. -/
theorem eq_of_sum_pow_betaNumber_eq [Nontrivial S] (hq : Transcendental S q)
    (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (h : ∑ i : Fin r, q ^ μ.betaNumber r i = ∑ i : Fin r, q ^ ν.betaNumber r i) : μ = ν := by
  have hsum (lam : YoungDiagram) : ∑ i : Fin r, q ^ lam.betaNumber r i =
      Polynomial.aeval q (∑ j ∈ lam.betaSet r, (Polynomial.X : Polynomial S) ^ j) := by
    rw [betaSet_def, sum_image fun i _ j _ hij ↦ (strictAnti_betaNumber _ r).injective hij]
    simp
  rw [hsum, hsum] at h
  refine eq_of_betaSet_eq hμ hν (Finset.ext fun j ↦ ?_)
  have := congrArg (fun p ↦ p.coeff j) (transcendental_iff_injective.1 hq h)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, sum_ite_eq] at this
  by_cases h₁ : j ∈ μ.betaSet r <;> by_cases h₂ : j ∈ ν.betaSet r <;> simp_all

/-- For `q` transcendental in characteristic zero, the sum of the `q^{μ_i}` over the row lengths
`μ_i`, `i < r`, of a diagram `μ` with at most `r` rows determines the diagram. -/
theorem eq_of_sum_pow_rowLen_eq [CharZero S] (hq : Transcendental S q)
    (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (h : ∑ i : Fin r, q ^ μ.rowLen i = ∑ i : Fin r, q ^ ν.rowLen i) : μ = ν := by
  have hsum (lam : YoungDiagram) : ∑ i : Fin r, q ^ lam.rowLen i =
      Polynomial.aeval q (∑ i : Fin r, (Polynomial.X : Polynomial S) ^ lam.rowLen i) := by
    simp
  rw [hsum, hsum] at h
  -- The coefficient of `X^j` counts the rows of length `j`.
  have hcount (j : ℕ) := congrArg (fun p ↦ p.coeff j) (transcendental_iff_injective.1 hq h)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, sum_boole, Nat.cast_inj] at hcount
  have hperm :
      (List.ofFn fun i : Fin r ↦ μ.rowLen i).Perm (List.ofFn fun i : Fin r ↦ ν.rowLen i) := by
    rw [List.perm_iff_count]
    intro j
    simpa [List.count_ofFn, eq_comm] using hcount j
  have hanti (lam : YoungDiagram) : Antitone fun i : Fin r ↦ lam.rowLen i :=
    fun i j hij ↦ lam.rowLen_anti i j hij
  have hrow := List.ofFn_injective
    (hperm.eq_of_pairwise' (hanti μ).sortedGE_ofFn.pairwise (hanti ν).sortedGE_ofFn.pairwise)
  refine rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < r
  · exact congrFun hrow ⟨i, hi⟩
  · rw [rowLen_eq_zero_iff.2 (hμ.trans (not_lt.1 hi)),
      rowLen_eq_zero_iff.2 (hν.trans (not_lt.1 hi))]

end YoungDiagram
