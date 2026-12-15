/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Data.Nat.Interval

/-!
# The divisor-sum recurrence for partition numbers

Write `p_S(n)` for the number of partitions of `n` whose parts satisfy a predicate `S`, and
`σ_S(k)` for the sum of the divisors of `k` satisfying `S`. This file proves
`n p_S(n) = ∑_{k=1}^{n} σ_S(k) p_S(n - k)` (DLMF 26.10.11), together with its specializations to
all partitions, `n p(n) = ∑_{k=1}^{n} σ(k) p(n - k)` (DLMF 27.14.7), and to partitions into
distinct parts, where `σ_S` becomes the sum of the odd divisors (DLMF 26.10.6). Its coefficientwise
restatement is the formal identity `X Π_S' = Π_S · ∑ σ_S(k) Xᵏ` for `Π_S = ∑ p_S(n) Xⁿ`, which is
how the recurrence enters the logarithmic derivative of the Euler product `∏ (1 - Xᵏ)`.

The proof is the combinatorial one asked for in Aigner, *A Course in Enumeration*, Exercise
3.77, rather than the classical one through the logarithmic derivative of the product formula.
For a permitted part `d > 0` (that is, `S d`), removing `j` copies of `d` is a bijection from the
partitions of `n` with parts in `S` and at least `j` parts equal to `d` onto the partitions of
`n - j d` with parts in `S`; summing over `j`, the total number of parts equal to `d` over all
partitions of `n` with parts in `S` is `∑_{1 ≤ j ≤ n / d} p_S(n - j d)`. These counting results,
`Nat.Partition.card_restricted_le_count` and `Nat.Partition.sum_count_parts_restricted`, are in
`TauCeti.Combinatorics.Enumerative.Partition.Basic`. Since `n` is the sum of the parts,
`n p_S(n)` is `∑_{d ∈ S} d` times that total, and collecting the terms with `j d = k` gives the
recurrence.

## Main results

* `Nat.Partition.mul_card_restricted_eq_sum`: the divisor-sum recurrence for `p_S`.
* `Nat.Partition.mul_card_eq_sum_sigma`: the case of all partitions, with `σ = σ₁`.
* `Nat.Partition.mul_card_distincts_eq_sum`: the case of partitions into distinct parts.
* `Nat.Partition.X_mul_derivative_powerSeriesMk_card_restricted`: the formal form
  `X Π_S' = Π_S · ∑ σ_S(k) Xᵏ` over every commutative semiring.
* `PowerSeries.coeff_mul_mk_of_apply_zero`: the coefficients of `f * mk g` when `g 0 = 0`.

## References

* F. W. J. Olver et al., *NIST Digital Library of Mathematical Functions* (DLMF), 26.10.6,
  26.10.11 and 27.14.7.
* M. Aigner, *A Course in Enumeration*, Springer GTM 238, 2007, Exercise 3.77, p. 134.
-/

public section

open Finset PowerSeries

namespace PowerSeries

/-- The coefficients of a product `f * mk g` with `g 0 = 0`, indexed by the exponent `j` of the
factor `mk g`: the term `j = 0` of the convolution vanishes. -/
theorem coeff_mul_mk_of_apply_zero {R : Type*} [Semiring R] {g : ℕ → R} (hg : g 0 = 0)
    (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * PowerSeries.mk g) = ∑ j ∈ Icc 1 n, coeff (n - j) f * g j := by
  rw [coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    range_eq_Ico, sum_eq_sum_Ico_succ_bot n.succ_pos]
  simp only [Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc, Prod.swap_prod_mk, coeff_mk, hg,
    mul_zero, zero_add]

end PowerSeries

namespace Nat.Partition

/-- **The divisor-sum recurrence for restricted partitions** (DLMF 26.10.11). For every `n` and
every predicate `S`, `n p_S(n) = ∑_{k=1}^{n} σ_S(k) p_S(n - k)`, where `σ_S(k)` is the sum of the
divisors of `k` satisfying `S`. -/
theorem mul_card_restricted_eq_sum (n : ℕ) (S : ℕ → Prop) [DecidablePred S] :
    n * #(restricted n S) =
      ∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors with S d, d) * #(restricted (n - k) S) := by
  -- Exchange the sums over `k` and over its divisors `d`.
  have hswap : ∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors with S d, d) * #(restricted (n - k) S) =
      ∑ d ∈ Icc 1 n with S d, ∑ k ∈ Icc 1 n with d ∣ k, d * #(restricted (n - k) S) := by
    simp_rw [sum_mul]
    refine sum_comm' fun k d => ?_
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨hdk, -⟩, hSd⟩
      exact ⟨⟨⟨h1, h2⟩, hdk⟩, ⟨Nat.pos_of_dvd_of_pos hdk h1, (Nat.le_of_dvd h1 hdk).trans h2⟩, hSd⟩
    · rintro ⟨⟨⟨h1, h2⟩, hdk⟩, -, hSd⟩
      exact ⟨⟨h1, h2⟩, ⟨hdk, by lia⟩, hSd⟩
  rw [hswap, card_eq_sum_ones, mul_sum, mul_one]
  -- Write `n` as the sum of the parts of each partition, then sum each part's multiplicity.
  rw [sum_congr rfl fun μ hμ => (sum_mul_count_parts_of_mem_restricted hμ).symm, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← mul_sum, sum_count_parts_restricted S (mem_filter.1 hd).2, mul_sum]
  -- The multiples `k` of `d` in `[1, n]` are the numbers `d j` with `j ∈ [1, n / d]`.
  rw [Nat.sum_Icc_filter_dvd_eq]
  exact sum_congr rfl fun j _ => by rw [Nat.mul_comm d j]

/-- **The divisor-sum recurrence for the partition numbers** (DLMF 27.14.7):
`n p(n) = ∑_{k=1}^{n} σ(k) p(n - k)`. -/
theorem mul_card_eq_sum_sigma (n : ℕ) :
    n * Fintype.card n.Partition =
      ∑ k ∈ Icc 1 n, ArithmeticFunction.sigma 1 k * Fintype.card (n - k).Partition := by
  have h (m : ℕ) : Fintype.card m.Partition = #(restricted m fun _ => True) := by
    simp [restricted]
  simp_rw [h, mul_card_restricted_eq_sum n (fun _ => True), filter_true,
    ArithmeticFunction.sigma_one_apply]

/-- **The divisor-sum recurrence for partitions into distinct parts** (DLMF 26.10.6):
`n Q(n) = ∑_{k=1}^{n} σ_odd(k) Q(n - k)`, where `σ_odd(k)` is the sum of the odd divisors of
`k`. -/
theorem mul_card_distincts_eq_sum (n : ℕ) :
    n * #(distincts n) =
      ∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors with Odd d, d) * #(distincts (n - k)) := by
  simp_rw [← card_odds_eq_card_distincts, odds, Nat.not_even_iff_odd]
  exact mul_card_restricted_eq_sum n Odd

/-- **The formal divisor-sum recurrence.** Over every commutative semiring, the generating
function `Π_S = ∑ p_S(n) Xⁿ` of the partitions with parts in `S` satisfies
`X Π_S' = Π_S · ∑ σ_S(k) Xᵏ`, where `σ_S(k)` is the sum of the divisors of `k` satisfying `S`. -/
theorem X_mul_derivative_powerSeriesMk_card_restricted (R : Type*) [CommSemiring R]
    (S : ℕ → Prop) [DecidablePred S] :
    X * d⁄dX (PowerSeries.mk fun n => (#(restricted n S) : R)) =
      PowerSeries.mk (fun n => (#(restricted n S) : R)) *
        PowerSeries.mk fun k => ((∑ d ∈ k.divisors with S d, d : ℕ) : R) := by
  ext n
  rcases n with _ | n
  · simp [coeff_mul]
  -- Index the convolution by the exponent `k` of the divisor-sum series, and drop its `k = 0`
  -- term, which vanishes since `0` has no divisors.
  rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, coeff_mul_mk_of_apply_zero]
  · simp only [coeff_mk]
    rw [mul_comm (#(restricted (n + 1) S) : R)]
    -- Over a general semiring the cast is not injective, so push the recurrence forward along it.
    norm_cast
    exact congrArg Nat.cast <|
      (mul_card_restricted_eq_sum (n + 1) S).trans (sum_congr rfl fun k _ => Nat.mul_comm _ _)
  · simp

end Nat.Partition
