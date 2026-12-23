/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.NumberTheory.SelbergSieve.UpperBound

import TauCeti.NumberTheory.SelbergSieve.Bounds
import TauCeti.NumberTheory.SelbergSieve.Error

/-!
# The absolute sum of Selberg's optimal weights for the reciprocal density

Consider a sieve whose density is `1 / p` at every prime `p` of its sieving product `P`, as for
the integers of an interval or of an arithmetic progression, sifted at a real cutoff `z`. Its
Selberg terms are `1 / φ(d)` on the divisors `d` of `P`, so the Selberg diagonal mass is
`G(z) = ∑_{d ∣ P, d < z} 1 / φ(d)`, and the optimal weights are
`λ_z(d) = μ(d) d G(z)⁻¹ ∑_{d ∣ l ∣ P, l < z} 1 / φ(l)`. Summing `d` over the divisors of each `l`
gives van Lint and Richert's evaluation of their absolute sum,

`∑_{d ∣ P} |λ_z(d)| = H(z) / G(z)`, where `H(z) = ∑_{l ∣ P, l < z} σ(l) / φ(l)`.

When every remainder of the sieve is at most `R`, the squared-weight error of Selberg's upper
bound is at most `R (∑_d |λ_z(d)|)²`, so the sifted sum is at most `X / G(z) + R (H(z) / G(z))²`
for the total mass `X`. This is the form of Selberg's sieve that Büthe uses for weighted sums
over primes, where the remainders are bounded uniformly but not by a count.

## Main results

* `BoundingSieve.diagonalMass_eq_sum_inv_totient`: `G(z) = ∑_{d ∣ P, d < z} 1 / φ(d)`, from
  `BoundingSieve.selbergTerms_eq_inv_totient`.
* `BoundingSieve.abs_optimalSelbergWeights_eq`: `|λ_z(d)| = d G(z)⁻¹ ∑_{d ∣ l ∣ P, l < z} 1 / φ(l)`.
* `BoundingSieve.sum_abs_optimalSelbergWeights_eq`: `∑_{d ∣ P} |λ_z(d)| = H(z) / G(z)`.
* `BoundingSieve.siftedSum_le_totalMass_div_diagonalMass_add_mul_sq`: Selberg's upper bound
  `S ≤ X / G(z) + R (H(z) / G(z))²` under a uniform remainder bound `R`, for `1 < z`.

## References

* J. H. van Lint and H.-E. Richert, *On primes in arithmetic progressions*, Acta Arith. 11
  (1965), 209–216: the evaluation of `∑ |λ_d|`.
* J. Büthe, *A Brun–Titchmarsh inequality for weighted sums over prime numbers*, Acta Arith.
  166 (2014), 289–299, arXiv:1410.7561, §3, proof of Proposition 3.2.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma Nat

namespace BoundingSieve

variable (s : BoundingSieve)

/-- For the density `1 / p` at the primes of the sieving product, the Selberg diagonal mass is
`G(z) = ∑_{d ∣ P, d < z} 1 / φ(d)`. -/
theorem diagonalMass_eq_sum_inv_totient
    (hnu : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → s.nu p = (p : ℝ)⁻¹) (z : ℝ) :
    s.diagonalMass z =
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), (φ d : ℝ)⁻¹ := by
  rw [diagonalMass_def]
  exact sum_congr rfl fun d hd ↦
    s.selbergTerms_eq_inv_totient hnu (Nat.dvd_of_mem_divisors (mem_filter.1 hd).1)

/-- For the density `1 / p` at the primes of the sieving product, the optimal Selberg weight at
`d` has absolute value `d G(z)⁻¹ ∑_{d ∣ l ∣ P, l < z} 1 / φ(l)`. When `d` does not divide the
sieving product both sides are `0`. -/
theorem abs_optimalSelbergWeights_eq
    (hnu : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → s.nu p = (p : ℝ)⁻¹) (z : ℝ) (d : ℕ) :
    |s.optimalSelbergWeights z d| = d * (s.diagonalMass z)⁻¹ *
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ ↦ d ∣ l ∧ (l : ℝ) < z), (φ l : ℝ)⁻¹ := by
  by_cases hd : d ∣ s.prodPrimes; swap
  · rw [filter_false_of_mem fun l hl h ↦ hd (h.1.trans (Nat.dvd_of_mem_divisors hl))]
    simp [hd]
  have hG : 0 ≤ s.diagonalMass z := by
    rw [s.diagonalMass_eq_sum_inv_totient hnu]
    exact sum_nonneg fun _ _ ↦ by positivity
  have hsum : 0 ≤ ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ ↦ d ∣ l ∧ (l : ℝ) < z),
      (φ l : ℝ)⁻¹ := sum_nonneg fun _ _ ↦ by positivity
  have hμ : |(μ d : ℝ)| = 1 := by
    rw [← Int.cast_abs, abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd),
      Int.cast_one]
  rw [optimalSelbergWeights_def, s.nu_eq_inv_of_dvd hnu hd,
    sum_congr rfl fun l hl ↦
      s.selbergTerms_eq_inv_totient hnu (Nat.dvd_of_mem_divisors (mem_filter.1 hl).1)]
  simp [hd, abs_mul, abs_of_nonneg hG, abs_of_nonneg hsum, hμ]

/-- **Van Lint and Richert's evaluation.** For the density `1 / p` at the primes of the sieving
product, the optimal Selberg weights at a cutoff `z` have absolute sum
`∑_{d ∣ P} |λ_z(d)| = H(z) / G(z)`, where `H(z) = ∑_{l ∣ P, l < z} σ(l) / φ(l)`. For `z ≤ 1` both
sides are `0`. -/
theorem sum_abs_optimalSelbergWeights_eq
    (hnu : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → s.nu p = (p : ℝ)⁻¹) (z : ℝ) :
    ∑ d ∈ s.prodPrimes.divisors, |s.optimalSelbergWeights z d| =
      (∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ ↦ (l : ℝ) < z), (σ 1 l : ℝ) / φ l) /
        s.diagonalMass z := by
  rw [sum_congr rfl fun d _ ↦ s.abs_optimalSelbergWeights_eq hnu z d]
  simp_rw [mul_sum]
  -- Exchange the sums over `d ∣ l` and `l ∣ P`, then sum `d` over the divisors of `l`.
  rw [sum_comm' (s' := fun l ↦ l.divisors) (t' := s.prodPrimes.divisors.filter
      fun l : ℕ ↦ (l : ℝ) < z) fun d l ↦ ?_, div_eq_mul_inv, sum_mul]
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [sigma_one_apply, Nat.cast_sum, ← sum_mul, ← sum_mul, div_eq_mul_inv]
    ring
  · simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨-, ⟨hlP, hP⟩, hdl, hlz⟩
      exact ⟨⟨hdl, ne_zero_of_dvd_ne_zero hP hlP⟩, ⟨hlP, hP⟩, hlz⟩
    · rintro ⟨⟨hdl, -⟩, ⟨hlP, hP⟩, hlz⟩
      exact ⟨⟨hdl.trans hlP, hP⟩, ⟨hlP, hP⟩, hdl, hlz⟩

/-- **Selberg's upper bound with van Lint and Richert's weight mass.** For the density `1 / p` at
the primes of the sieving product, a cutoff `1 < z` and remainders `|r_d| ≤ R` at every divisor of
the sieving product, `S ≤ X / G(z) + R (H(z) / G(z))²` with `H(z) = ∑_{l ∣ P, l < z} σ(l) / φ(l)`.
-/
theorem siftedSum_le_totalMass_div_diagonalMass_add_mul_sq
    (hnu : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → s.nu p = (p : ℝ)⁻¹) {z : ℝ} (hz : 1 < z)
    {R : ℝ} (hR : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ R) :
    s.siftedSum ≤ s.totalMass / s.diagonalMass z +
      R * ((∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ ↦ (l : ℝ) < z), (σ 1 l : ℝ) / φ l) /
        s.diagonalMass z) ^ 2 := by
  rw [← s.sum_abs_optimalSelbergWeights_eq hnu z]
  exact (s.siftedSum_le_totalMass_div_diagonalMass_add_errSum hz).trans
    (add_le_add_right (s.errSum_lambdaSquared_le_const_mul_sum_abs_sq _ hR) _)

end BoundingSieve
