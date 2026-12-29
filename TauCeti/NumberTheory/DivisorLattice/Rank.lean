/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Data.Nat.Factorization.Divisors

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Order.SymmetricChainDecomposition.CentralLevel

/-!
# The rank numbers of the lattice of divisors

The divisors of `n ≠ 0`, ordered by divisibility, form a graded lattice in which the rank of `d` is
`Ω d`, the number of prime factors of `d` counted with multiplicity. This file studies the rank
numbers `n.divisorRank k`, the number of divisors `d` of `n` with `Ω d = k`. Their generating
function is `∏ p ∈ n.primeFactors, (1 + X + ⋯ + X ^ n.factorization p)`; they are symmetric about
`Ω n / 2` and add up to the number of divisors of `n`.

The main result bounds the middle rank number, which is the largest size of an antichain of divisors
by `IsAntichain.sperner_divisors`: its proportion among all divisors is at most the proportion
`(Ω n).choose (Ω n / 2) / 2 ^ Ω n` found in a squarefree number with as many prime factors. Such a
comparison fails away from the middle: `1` is one of the three divisors of `4`, but one of the four
divisors of `6`.

## Main definitions

* `Nat.divisorRank n k`: the number of divisors `d` of `n` with `Ω d = k`.

## Main results

* `Nat.sum_range_divisorRank_mul_pow`: the generating function of the rank numbers.
* `Nat.divisorRank_cardFactors_sub`: symmetry of the rank numbers.
* `Nat.divisorRank_of_squarefree`: for squarefree `n` they are binomial coefficients.
* `Nat.divisorRank_half_mul_two_pow_le`: the bound for the middle rank number.

## References

* J. Eddy, E. Fuchs, M. Litman, D. Martin, N. Tripeny, *Connectivity of Markoff mod-p graphs and
  maximal divisors*, author revision of 29 July 2024, Notation 3.17 and Lemmas 3.18–3.19.
-/

public section

open Finset Polynomial
open scoped ArithmeticFunction.Omega

namespace Nat

/-- `n.divisorRank k` is the number of divisors of `n` with exactly `k` prime factors, counted with
multiplicity. It is the size of level `k` of the lattice of divisors of `n`. -/
def divisorRank (n k : ℕ) : ℕ := #{d ∈ n.divisors | Ω d = k}

/-- The rank number `n.divisorRank k` counts the divisors `d` of `n` with `Ω d = k`. -/
theorem divisorRank_def (n k : ℕ) : n.divisorRank k = #{d ∈ n.divisors | Ω d = k} := (rfl)

@[simp]
theorem divisorRank_zero_left (k : ℕ) : divisorRank 0 k = 0 := by simp [divisorRank_def]

/-- The rank numbers of `n ≠ 0` are those of the product of the chains of possible exponents. -/
private theorem divisorRank_eq_card_piFin {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    n.divisorRank k =
      #{f : (p : n.primeFactors) → Fin (n.factorization p + 1) | ∑ p, (f p : ℕ) = k} :=
  card_filter_cardFactors_eq_card_piFin n hn k

/-- No divisor of `n` has more prime factors than `n`. -/
theorem divisorRank_eq_zero_of_lt {n k : ℕ} (h : Ω n < k) : n.divisorRank k = 0 := by
  rw [divisorRank_def, Finset.card_eq_zero, filter_eq_empty_iff]
  intro d hd hk
  exact h.not_ge (hk ▸ cardFactors_le_of_mem_divisors hd)

/-- **Symmetry of the rank numbers**: `n` has as many divisors with `Ω n - k` prime factors as with
`k` prime factors. -/
theorem divisorRank_cardFactors_sub {n k : ℕ} (hk : k ≤ Ω n) :
    n.divisorRank (Ω n - k) = n.divisorRank k := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [divisorRank_eq_card_piFin hn, divisorRank_eq_card_piFin hn, ← sum_primeFactors_factorization]
  exact TauCeti.card_filter_sum_eq_sub_piFin (sum_primeFactors_factorization n ▸ hk)

/-- Only `1` has no prime factors. -/
@[simp]
theorem divisorRank_zero_right {n : ℕ} (hn : n ≠ 0) : n.divisorRank 0 = 1 := by
  rw [divisorRank_def, card_eq_one]
  refine ⟨1, ext fun d ↦ ?_⟩
  simp only [mem_filter, mem_divisors, ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one,
    mem_singleton]
  constructor
  · rintro ⟨⟨hd, -⟩, rfl | rfl⟩
    · exact absurd (zero_dvd_iff.1 hd) hn
    · rfl
  · rintro rfl
    exact ⟨⟨one_dvd n, hn⟩, Or.inr rfl⟩

/-- Only `n` itself has as many prime factors as `n`. -/
@[simp]
theorem divisorRank_cardFactors {n : ℕ} (hn : n ≠ 0) : n.divisorRank (Ω n) = 1 := by
  rw [← divisorRank_zero_right hn, ← divisorRank_cardFactors_sub (Nat.zero_le _), Nat.sub_zero]

/-- The generating function of `Ω` over the divisors of `n` is the product over the primes `p ∣ n`
of the geometric sums `1 + x + ⋯ + x ^ n.factorization p`. -/
theorem sum_divisors_pow_cardFactors {R : Type*} [CommSemiring R] {n : ℕ} (hn : n ≠ 0) (x : R) :
    ∑ d ∈ n.divisors, x ^ Ω d =
      ∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p + 1), x ^ j := by
  calc ∑ d ∈ n.divisors, x ^ Ω d
      = ∑ d : n.divisors, x ^ ∑ p, (divisorsFactorizationRelIso n hn d p : ℕ) := by
        rw [← sum_coe_sort]
        simp only [cardFactors_eq_sum_divisorsFactorizationRelIso n hn]
    _ = ∑ f : (p : n.primeFactors) → Fin (n.factorization p + 1), x ^ ∑ p, (f p : ℕ) :=
        (divisorsFactorizationRelIso n hn).toEquiv.sum_comp fun f ↦ x ^ ∑ p, (f p : ℕ)
    _ = ∏ p : n.primeFactors, ∑ j : Fin (n.factorization p + 1), x ^ (j : ℕ) := by
        simp only [Fintype.prod_sum, prod_pow_eq_pow_sum]
    _ = _ := by
        simp only [Fin.sum_univ_eq_sum_range fun j ↦ x ^ j]
        exact prod_coe_sort _ fun p ↦ ∑ j ∈ range (n.factorization p + 1), x ^ j

/-- Summing over the divisors of `n` a function of the number of prime factors amounts to a sum over
the ranks weighted by the rank numbers. -/
theorem sum_divisors_apply_cardFactors {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ d ∈ n.divisors, f (Ω d) = ∑ k ∈ range (Ω n + 1), n.divisorRank k • f k := by
  have h : ∀ d ∈ n.divisors, Ω d ∈ range (Ω n + 1) := fun d hd ↦
    mem_range_succ_iff.2 (cardFactors_le_of_mem_divisors hd)
  rw [← sum_fiberwise_of_maps_to' h f]
  simp only [sum_const, divisorRank_def]

/-- **The generating function of the rank numbers.** For `n = ∏ p ^ a_p` the polynomial
`∑ k, n.divisorRank k * X ^ k` is `∏ p, (1 + X + ⋯ + X ^ a_p)`; the statement holds for every
element `x` of a commutative semiring, in particular for the variable of a polynomial ring. -/
theorem sum_range_divisorRank_mul_pow {R : Type*} [CommSemiring R] {n : ℕ} (hn : n ≠ 0) (x : R) :
    ∑ k ∈ range (Ω n + 1), (n.divisorRank k : R) * x ^ k =
      ∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p + 1), x ^ j := by
  simp only [← sum_divisors_pow_cardFactors hn, sum_divisors_apply_cardFactors n fun k ↦ x ^ k,
    nsmul_eq_mul]

/-- The rank number `n.divisorRank k` is the coefficient of `X ^ k` in the polynomial
`∏ p ∈ n.primeFactors, (1 + X + ⋯ + X ^ n.factorization p)`. -/
theorem divisorRank_eq_coeff {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    n.divisorRank k =
      (∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p + 1), (X : ℕ[X]) ^ j).coeff k := by
  simp only [← sum_divisors_pow_cardFactors hn, finsetSum_coeff, coeff_X_pow, divisorRank_def,
    card_filter, eq_comm]

/-- The rank numbers of `n` add up to its number of divisors. -/
theorem sum_range_divisorRank (n : ℕ) :
    ∑ k ∈ range (Ω n + 1), n.divisorRank k = #n.divisors := by
  simpa using (sum_divisors_apply_cardFactors n fun _ ↦ (1 : ℕ)).symm

/-- The rank numbers of a squarefree number are binomial coefficients. -/
theorem divisorRank_of_squarefree {n : ℕ} (hn : Squarefree n) (k : ℕ) :
    n.divisorRank k = (Ω n).choose k := by
  have hfactor : ∀ p ∈ n.primeFactors,
      ∑ j ∈ range (n.factorization p + 1), (X : ℕ[X]) ^ j = 1 + X := fun p hp ↦ by
    rw [factorization_eq_one_of_squarefree hn (prime_of_mem_primeFactors hp)
      (dvd_of_mem_primeFactors hp)]
    simp [sum_range_succ]
  rw [divisorRank_eq_coeff hn.ne_zero, prod_congr rfl hfactor, prod_const, coeff_one_add_X_pow,
    Nat.cast_id, ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).2 hn]

/-- **The middle rank number.** Among the divisors of `n`, the proportion of those with `Ω n / 2`
prime factors is at most `(Ω n).choose (Ω n / 2) / 2 ^ Ω n`, its value for a squarefree number with
as many prime factors. The statement is free of denominators and includes `n = 0`. -/
theorem divisorRank_half_mul_two_pow_le (n : ℕ) :
    n.divisorRank (Ω n / 2) * 2 ^ Ω n ≤ #n.divisors * (Ω n).choose (Ω n / 2) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have h := TauCeti.card_filter_sum_eq_half_mul_two_pow_le_piFin fun p : n.primeFactors ↦
    n.factorization p
  rwa [sum_primeFactors_factorization, ← divisorRank_eq_card_piFin hn,
    prod_coe_sort n.primeFactors fun p ↦ n.factorization p + 1, ← card_divisors hn] at h

end Nat
