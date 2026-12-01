/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.Patterns
public import Mathlib.Tactic.NormNum.GCD

/-!
# Examples of divisibility patterns

All examples use the uniform probability measure on `{1, …, N}`.

* The empty set of moduli divides every sample point. For `P = {2, 3}` the probability that both
  divide the sample is `0` for `N = 5` and `1 / 6` for `N = 6`. Without coprimality the product
  of the moduli is the wrong denominator: for `N = 4`, both `2` and `4` divide the sample with
  probability `1 / 4`, through `lcm 2 4 = 4`, while `⌊4 / 8⌋ / 4 = 0`.
* For `N = 5` the pattern "`2` divides, `3` does not" has probability `2 / 5`, at distance `1 / 15`
  from the Bernoulli value `1 / 2 * (1 - 1 / 3) = 1 / 3`.
* Over the complete period `N = 6` the atoms of `P = {2, 3}` have exactly the Bernoulli
  probabilities: `1 / 3` for neither, `1 / 3` for only `2`, `1 / 6` for only `3` and `1 / 6` for
  both. For `N = 5` the atoms "only `3`" and "both" have probabilities `1 / 5` and `0` instead.
* A pattern requiring and excluding the same prime is empty, while the product
  `1 / 2 * (1 - 1 / 2) = 1 / 4` is not `0`, so disjointness cannot be dropped from the comparison.
-/

open MeasureTheory Finset TauCeti.Probability

-- Every sample point is divisible by all members of the empty set.
example (m : ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ d ∈ (∅ : Finset ℕ), d ∣ n} = 1 := by
  rw [empiricalMeasure_add_one_real_forall_dvd, Finset.lcm_empty, Nat.div_one]
  have hm : (m + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero m
  push_cast
  exact div_self hm

-- For `N = 5` no sample point is divisible by both `2` and `3`.
example : (empiricalMeasure (· + 1) 4 : Measure ℕ).real {n | ∀ d ∈ ({2, 3} : Finset ℕ), d ∣ n} =
    0 := by
  rw [empiricalMeasure_add_one_real_forall_dvd_of_pairwise_coprime
    (by norm_num [Set.pairwise_pair])]
  norm_num

-- For `N = 6` exactly one sample point, `6`, is divisible by both `2` and `3`.
example : (empiricalMeasure (· + 1) 5 : Measure ℕ).real {n | ∀ d ∈ ({2, 3} : Finset ℕ), d ∣ n} =
    1 / 6 := by
  rw [empiricalMeasure_add_one_real_forall_dvd_of_pairwise_coprime
    (by norm_num [Set.pairwise_pair])]
  norm_num

-- Without coprimality the denominator is the `lcm`: for `N = 4`, `2` and `4` both divide `4`.
example : (empiricalMeasure (· + 1) 3 : Measure ℕ).real {n | ∀ d ∈ ({2, 4} : Finset ℕ), d ∣ n} =
    1 / 4 := by
  rw [empiricalMeasure_add_one_real_forall_dvd]
  norm_num [lcm_eq_nat_lcm]

-- For `N = 5` the pattern "`2` divides, `3` does not" holds at `2` and `4`.
example : (empiricalMeasure (· + 1) 4 : Measure ℕ).real
    {n | (∀ p ∈ ({2} : Finset ℕ), p ∣ n) ∧ ∀ q ∈ ({3} : Finset ℕ), ¬q ∣ n} = 2 / 5 := by
  rw [empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd,
    ← LawfulSingleton.insert_empty_eq, sum_powerset_insert (notMem_empty _)]
  norm_num [lcm_eq_nat_lcm]

-- Over the complete period `N = 6`, the atom "`2` divides, `3` does not" has the Bernoulli
-- probability `1 / 2 * (1 - 1 / 3) = 1 / 3`.
example : (empiricalMeasure (· + 1) 5 : Measure ℕ).real
    {n | (∀ p ∈ ({2} : Finset ℕ), p ∣ n) ∧ ∀ q ∈ ({3} : Finset ℕ), ¬q ∣ n} = 1 / 3 := by
  rw [empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd_of_dvd (by simp)
    (by norm_num [Set.pairwise_pair]) (by decide)]
  norm_num

-- Over the complete period `N = 6`, the atom "neither `2` nor `3` divides" has the Bernoulli
-- probability `(1 - 1 / 2) * (1 - 1 / 3) = 1 / 3`.
example : (empiricalMeasure (· + 1) 5 : Measure ℕ).real
    {n | (∀ p ∈ (∅ : Finset ℕ), p ∣ n) ∧ ∀ q ∈ ({2, 3} : Finset ℕ), ¬q ∣ n} = 1 / 3 := by
  rw [empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd_of_dvd (by simp)
    (by norm_num [Set.pairwise_pair]) (by decide)]
  norm_num

-- For `N = 5` the atom "`3` divides, `2` does not" has probability `1 / 5`, not the Bernoulli
-- value `1 / 6`.
example : (empiricalMeasure (· + 1) 4 : Measure ℕ).real
    {n | (∀ p ∈ ({3} : Finset ℕ), p ∣ n) ∧ ∀ q ∈ ({2} : Finset ℕ), ¬q ∣ n} = 1 / 5 := by
  rw [empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd,
    ← LawfulSingleton.insert_empty_eq, sum_powerset_insert (notMem_empty _)]
  norm_num [lcm_eq_nat_lcm]

-- Requiring and excluding `2` at once gives the empty event, whatever `N` is.
example (m : ℕ) : (empiricalMeasure (· + 1) m : Measure ℕ).real
    {n | (∀ p ∈ ({2} : Finset ℕ), p ∣ n) ∧ ∀ q ∈ ({2} : Finset ℕ), ¬q ∣ n} = 0 := by
  rw [empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd,
    ← LawfulSingleton.insert_empty_eq, sum_powerset_insert (notMem_empty _)]
  simp [lcm_eq_nat_lcm]
