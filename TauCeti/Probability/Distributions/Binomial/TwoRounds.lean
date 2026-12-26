/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial

/-!
# Binomial trials in two rounds

Try each of `n` items once with success probability `p`, and then try each item that failed once
more with success probability `q`. An item succeeds in one of the two rounds with probability
`1 - (1 - p) (1 - q)`, independently of the others, so the total number of successes has the law
`Bin(n, 1 - (1 - p) (1 - q))`. For example, a vertex of a binomial random graph that is not
adjacent to one explored vertex may still be adjacent to the next one.

The success probability is written with the symmetry `σ x = 1 - x` of the unit interval, as
`σ (σ p * σ q)`.

## Main results

* `TauCeti.Probability.lintegral_binomial_sub_setOf_add_mem`: the probability that the total number
  of successes lies in a set.
* `TauCeti.Probability.binomial_bind_map_add_binomial_sub`: the law of the total number of
  successes.
-/

public section

open Finset MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace TauCeti.Probability

/-- The binomial weights of `r` successes in a first round and `i - r` in a second one add up to
the binomial weight of `i` successes in total. -/
private lemma sum_choose_mul_choose_sub (n i : ℕ) (p q : ℝ) :
    ∑ r ∈ range (i + 1), (n.choose r * p ^ r * (1 - p) ^ (n - r)) *
        ((n - r).choose (i - r) * q ^ (i - r) * (1 - q) ^ (n - r - (i - r))) =
      n.choose i * (1 - (1 - p) * (1 - q)) ^ i * ((1 - p) * (1 - q)) ^ (n - i) := by
  rcases lt_or_ge n i with hi | hi
  · rw [Nat.choose_eq_zero_of_lt hi]
    refine (sum_eq_zero fun r _ ↦ ?_).trans (by simp)
    rcases lt_or_ge n r with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · rw [Nat.choose_eq_zero_of_lt (show n - r < i - r by omega)]
      simp
  rw [show 1 - (1 - p) * (1 - q) = p + (1 - p) * q by ring, add_pow, mul_sum, sum_mul]
  refine sum_congr rfl fun r hr ↦ ?_
  have hri : r ≤ i := mem_range_succ_iff.1 hr
  have hch : (n.choose r : ℝ) * (n - r).choose (i - r) = n.choose i * i.choose r := by
    exact_mod_cast (Nat.choose_mul hri).symm
  have hpow : (1 - p) ^ (n - r) = (1 - p) ^ (i - r) * (1 - p) ^ (n - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [show n - r - (i - r) = n - i by omega, hpow, mul_pow, mul_pow]
  linear_combination p ^ r * (1 - p) ^ (i - r) * (1 - p) ^ (n - i) * q ^ (i - r) *
    (1 - q) ^ (n - i) * hch

/-- **Binomial trials in two rounds.** The law of the total number of successes when each of `n`
items is tried with success probability `p`, and each item that failed is tried again with success
probability `q`, is `Bin(n, 1 - (1 - p) (1 - q))`. -/
theorem binomial_bind_map_add_binomial_sub (n : ℕ) (p q : I) :
    (Bin(n, p).bind fun r ↦ Bin(n - r, q).map (r + ·)) = Bin(n, σ (σ p * σ q)) := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton i) Measurable.of_discrete.aemeasurable,
    lintegral_countable', tsum_eq_sum (s := range (i + 1)) fun r hr ↦ ?_, binomial_singleton]
  · simp only [coe_symm_eq, Set.Icc.coe_mul, sub_sub_cancel]
    rw [← sum_choose_mul_choose_sub, ENNReal.ofReal_sum_of_nonneg fun r _ ↦
      mul_nonneg binomial_nonneg binomial_nonneg]
    refine sum_congr rfl fun r hr ↦ ?_
    have hpre : (r + ·) ⁻¹' {i} = ({i - r} : Set ℕ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have := mem_range_succ_iff.1 hr
      omega
    rw [Measure.map_apply .of_discrete (measurableSet_singleton i), hpre, binomial_singleton,
      binomial_singleton, mul_comm, ENNReal.ofReal_mul binomial_nonneg]
  · -- More than `i` successes in the first round exclude a total of `i`.
    have hpre : (r + ·) ⁻¹' {i} = (∅ : Set ℕ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      have := mem_range_succ_iff.not.1 hr
      omega
    rw [Measure.map_apply .of_discrete (measurableSet_singleton i), hpre, measure_empty, zero_mul]

/-- The probability that the total number of successes in two rounds of binomial trials lies in a
set `S`, as an integral over the number `r` of successes in the first round. -/
theorem lintegral_binomial_sub_setOf_add_mem (n : ℕ) (p q : I) (S : Set ℕ) :
    ∫⁻ r, Bin(n - r, q) {x | r + x ∈ S} ∂Bin(n, p) = Bin(n, σ (σ p * σ q)) S := by
  rw [← binomial_bind_map_add_binomial_sub,
    Measure.bind_apply .of_discrete (Measurable.of_discrete.aemeasurable)]
  exact lintegral_congr fun r ↦ (Measure.map_apply .of_discrete .of_discrete).symm

end TauCeti.Probability
