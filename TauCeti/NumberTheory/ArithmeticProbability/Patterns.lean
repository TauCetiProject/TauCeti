/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.Divisibility
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Divisibility patterns of a uniform positive integer

For `m : ℕ` put `N = m + 1` and let `μ_N = empiricalMeasure (· + 1) m` be the uniform probability
measure on `{1, …, N}`. For finite sets `S` and `T` of moduli, the *divisibility pattern*
`E(S, T)` is the event that every `p ∈ S` divides the sample and no `q ∈ T` does. When `S` and `T`
are disjoint sets of primes, the independent Bernoulli model, in which the events `p ∣ n` are
independent of probability `1 / p`, gives `E(S, T)` the probability

  `b(S, T) = (∏ p ∈ S, 1 / p) * ∏ q ∈ T, (1 - 1 / q)`.

This file compares `μ_N(E(S, T))` with `b(S, T)`.

* The event that every `d ∈ s` divides the sample is the event that `lcm s` divides it, so its
  probability is `⌊N / lcm s⌋ / N`; for pairwise coprime moduli, in particular for distinct
  primes, `lcm s` is the product `∏ d ∈ s, d`, and the probability is at most `∏ d ∈ s, 1 / d`.
* Inclusion–exclusion over the excluded moduli gives the exact signed formula
  `μ_N(E(S, T)) = ∑ U ⊆ T, (-1) ^ |U| ⌊N / lcm (S ∪ U)⌋ / N` for all finite `S` and `T`.
* For disjoint `S` and `T` with `S ∪ T` pairwise coprime, `μ_N(E(S, T))` lies within `2 ^ |T| / N`
  of `b(S, T)`, and equals it over a complete period, when every member of `S ∪ T` divides `N`.
  Taking `S ⊆ P` and `T = P \ S` covers every Boolean divisibility atom of a finite set `P` of
  pairwise coprime moduli; on a complete period the atoms have exactly the Bernoulli product law.
* Summed over all `2 ^ |P|` atoms of `P`, the errors total at most `3 ^ |P| / N`.

No independence is assumed: distinct primes need not give independent events under `μ_N` (for
`N = 5` no sample point is divisible by both `2` and `3`). Each comparison is an exact
inclusion–exclusion identity followed by the counting error of a single divisibility event. The
summed bound is informative only while `3 ^ |P|` is small compared with `N`; it is a finite
comparison, not a growing-prime theorem.

## References

* T. Tao, *254A, Supplement 4: Probabilistic models and heuristics for the primes*, lecture
  notes (2015), Section 3.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti

namespace Probability

/-- Under the uniform probability measure on `{1, …, N}`, the probability that every member of a
finite set `s` divides the sample is `⌊N / lcm s⌋ / N`. -/
theorem empiricalMeasure_add_one_real_forall_dvd (m : ℕ) (s : Finset ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ d ∈ s, d ∣ n} =
      ((m + 1) / s.lcm id : ℕ) / (m + 1 : ℝ) := by
  have : {n | ∀ d ∈ s, d ∣ n} = {n | s.lcm id ∣ n} := by
    ext n
    simp [Finset.lcm_dvd_iff]
  rw [this, empiricalMeasure_add_one_real_dvd]

/-- Under the uniform probability measure on `{1, …, N}`, the probability that every member of a
finite pairwise coprime set `s`, for instance a set of primes, divides the sample is
`⌊N / ∏ d ∈ s, d⌋ / N`. -/
theorem empiricalMeasure_add_one_real_forall_dvd_of_pairwise_coprime {s : Finset ℕ}
    (hs : (s : Set ℕ).Pairwise Nat.Coprime) (m : ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ d ∈ s, d ∣ n} =
      ((m + 1) / ∏ d ∈ s, d : ℕ) / (m + 1 : ℝ) := by
  rw [empiricalMeasure_add_one_real_forall_dvd, Finset.lcm_eq_prod (f := id) hs,
    Function.id_def]

/-- Under the uniform probability measure on `{1, …, N}`, the probability that every member of a
finite pairwise coprime family `d i`, `i ∈ s`, divides the sample is at most `∏ i ∈ s, 1 / d i`,
the value of the independent model. -/
theorem empiricalMeasure_add_one_real_forall_dvd_le_prod_inv {ι : Type*} {s : Finset ι}
    {d : ι → ℕ} (hd : (s : Set ι).Pairwise (Nat.Coprime.onFun d)) (m : ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ i ∈ s, d i ∣ n} ≤
      ∏ i ∈ s, (d i : ℝ)⁻¹ := by
  have : {n | ∀ i ∈ s, d i ∣ n} = {n | s.lcm d ∣ n} := by
    ext n
    simp [Finset.lcm_dvd_iff]
  rw [this, Finset.lcm_eq_prod hd, prod_inv_distrib, ← Nat.cast_prod]
  exact empiricalMeasure_add_one_real_dvd_le_inv m _

/-- The indicator of a divisibility pattern, expanded by inclusion–exclusion over the excluded
moduli. -/
private lemma ite_forall_dvd_and_forall_not_dvd_eq_sum (S T : Finset ℕ) (n : ℕ) :
    (if (∀ p ∈ S, p ∣ n) ∧ ∀ q ∈ T, ¬q ∣ n then (1 : ℝ) else 0) =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ #U * if (S ∪ U).lcm id ∣ n then 1 else 0 := by
  have hT : (∏ q ∈ T, (1 - if q ∣ n then (1 : ℝ) else 0)) =
      ∏ q ∈ T, if ¬q ∣ n then (1 : ℝ) else 0 :=
    prod_congr rfl fun q _ => by split_ifs <;> simp
  -- The indicator of the conjunction is the product of the indicators of its two halves.
  have hST : (if (∀ p ∈ S, p ∣ n) ∧ ∀ q ∈ T, ¬q ∣ n then (1 : ℝ) else 0) =
      (∏ p ∈ S, if p ∣ n then (1 : ℝ) else 0) * ∏ q ∈ T, (1 - if q ∣ n then (1 : ℝ) else 0) := by
    rw [hT, prod_boole, prod_boole, ite_zero_mul_ite_zero, mul_one]
  rw [hST, prod_sub, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  simp only [prod_const_one, mul_one, prod_boole, Finset.lcm_dvd_iff, id, forall_mem_union]
  rw [mul_left_comm, ite_zero_mul_ite_zero, one_mul]

/-- Inclusion–exclusion for divisibility patterns: under the uniform probability measure on
`{1, …, N}`, the probability that every `p ∈ S` divides the sample and no `q ∈ T` does is
`∑ U ⊆ T, (-1) ^ |U| ⌊N / lcm (S ∪ U)⌋ / N`. -/
theorem empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd (m : ℕ) (S T : Finset ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | (∀ p ∈ S, p ∣ n) ∧ ∀ q ∈ T, ¬q ∣ n} =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ #U * (((m + 1) / (S ∪ U).lcm id : ℕ) / (m + 1 : ℝ)) := by
  rw [← integral_indicator_one .of_discrete, integral_empiricalMeasure_add_one, smul_eq_mul]
  have h (k : ℕ) : ({n | (∀ p ∈ S, p ∣ n) ∧ ∀ q ∈ T, ¬q ∣ n} : Set ℕ).indicator 1 (k + 1) =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ #U * if (S ∪ U).lcm id ∣ k + 1 then 1 else 0 := by
    rw [← ite_forall_dvd_and_forall_not_dvd_eq_sum]
    simp [Set.indicator_apply]
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [← mul_sum, sum_range_ite_dvd_add_one]
  ring

/-! ### Comparison with the Bernoulli product -/

/-- For disjoint `S` and `T` with `S ∪ T` pairwise coprime, the Bernoulli product is the
inclusion–exclusion sum of the reciprocals of `lcm (S ∪ U)`, `U ⊆ T`. -/
private lemma prod_inv_mul_prod_one_sub_inv_eq_sum {S T : Finset ℕ} (hST : Disjoint S T)
    (h : ((S ∪ T : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime) :
    (∏ p ∈ S, (p : ℝ)⁻¹) * ∏ q ∈ T, (1 - (q : ℝ)⁻¹) =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ #U * (((S ∪ U).lcm id : ℕ) : ℝ)⁻¹ := by
  rw [prod_sub, mul_sum]
  refine sum_congr rfl fun U hU => ?_
  have hUT := mem_powerset.1 hU
  rw [Finset.lcm_eq_prod (f := id) (h.mono (coe_subset.2 (union_subset_union subset_rfl hUT))),
    Nat.cast_prod, ← prod_inv_distrib, prod_union (hST.mono_right hUT), prod_const_one, mul_one]
  simp only [id]
  ring

/-- For disjoint `S` and `T` with `S ∪ T` pairwise coprime, the deviation of the probability of
the pattern `E(S, T)` from the Bernoulli product is the signed sum of the counting errors of the
events `lcm (S ∪ U) ∣ n`, `U ⊆ T`. -/
private lemma empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd_sub_prod_eq_sum
    {S T : Finset ℕ} (hST : Disjoint S T) (h : ((S ∪ T : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime)
    (m : ℕ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | (∀ p ∈ S, p ∣ n) ∧ ∀ q ∈ T, ¬q ∣ n} -
        (∏ p ∈ S, (p : ℝ)⁻¹) * ∏ q ∈ T, (1 - (q : ℝ)⁻¹) =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ #U *
        ((empiricalMeasure (· + 1) m : Measure ℕ).real {n | (S ∪ U).lcm id ∣ n} -
          (((S ∪ U).lcm id : ℕ) : ℝ)⁻¹) := by
  rw [empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd,
    prod_inv_mul_prod_one_sub_inv_eq_sum hST h, ← sum_sub_distrib]
  simp_rw [mul_sub, empiricalMeasure_add_one_real_dvd]

/-- For disjoint finite sets `S` and `T` whose union is pairwise coprime, for instance disjoint
sets of primes, the probability under the uniform measure on `{1, …, N}` that every `p ∈ S`
divides the sample and no `q ∈ T` does is within `2 ^ |T| / N` of the Bernoulli product
`(∏ p ∈ S, 1 / p) * ∏ q ∈ T, (1 - 1 / q)`. -/
theorem abs_empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd_sub_prod_le
    {S T : Finset ℕ} (hST : Disjoint S T) (h : ((S ∪ T : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime)
    (m : ℕ) :
    |(empiricalMeasure (· + 1) m : Measure ℕ).real {n | (∀ p ∈ S, p ∣ n) ∧ ∀ q ∈ T, ¬q ∣ n} -
        (∏ p ∈ S, (p : ℝ)⁻¹) * ∏ q ∈ T, (1 - (q : ℝ)⁻¹)| ≤ 2 ^ #T / (m + 1 : ℝ) := by
  rw [empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd_sub_prod_eq_sum hST h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ U ∈ T.powerset, (m + 1 : ℝ)⁻¹ := sum_le_sum fun U _ => by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact abs_empiricalMeasure_add_one_real_dvd_sub_inv_le m _
    _ = 2 ^ #T / (m + 1 : ℝ) := by simp [div_eq_mul_inv]

/-- Over a complete period, when every member of `S ∪ T` divides `N`, the probability under the
uniform measure on `{1, …, N}` that every `p ∈ S` divides the sample and no `q ∈ T` does is exactly
the Bernoulli product `(∏ p ∈ S, 1 / p) * ∏ q ∈ T, (1 - 1 / q)`, for disjoint `S` and `T` whose
union is pairwise coprime. -/
theorem empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd_of_dvd {S T : Finset ℕ}
    (hST : Disjoint S T) (h : ((S ∪ T : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime) {m : ℕ}
    (hm : ∀ d ∈ S ∪ T, d ∣ m + 1) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | (∀ p ∈ S, p ∣ n) ∧ ∀ q ∈ T, ¬q ∣ n} =
      (∏ p ∈ S, (p : ℝ)⁻¹) * ∏ q ∈ T, (1 - (q : ℝ)⁻¹) := by
  rw [← sub_eq_zero,
    empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd_sub_prod_eq_sum hST h]
  refine sum_eq_zero fun U hU => ?_
  rw [empiricalMeasure_add_one_real_dvd_of_dvd, sub_self, mul_zero]
  exact Finset.lcm_dvd_iff.2 fun d hd =>
    hm d (union_subset_union subset_rfl (mem_powerset.1 hU) hd)

/-- For a finite pairwise coprime set `P`, for instance a set of primes, the errors of the
`2 ^ |P|` Boolean divisibility atoms of `P` against the Bernoulli product law total at most
`3 ^ |P| / N`: summed over `S ⊆ P`, the probability under the uniform measure on `{1, …, N}` that
exactly the members of `S` among those of `P` divide the sample differs from
`(∏ p ∈ S, 1 / p) * ∏ q ∈ P \ S, (1 - 1 / q)` by at most `3 ^ |P| / N` in total. -/
theorem sum_abs_empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd_sub_prod_le
    {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) (m : ℕ) :
    ∑ S ∈ P.powerset,
        |(empiricalMeasure (· + 1) m : Measure ℕ).real
            {n | (∀ p ∈ S, p ∣ n) ∧ ∀ q ∈ P \ S, ¬q ∣ n} -
          (∏ p ∈ S, (p : ℝ)⁻¹) * ∏ q ∈ P \ S, (1 - (q : ℝ)⁻¹)| ≤ 3 ^ #P / (m + 1 : ℝ) := by
  calc _ ≤ ∑ S ∈ P.powerset, (2 : ℝ) ^ #(P \ S) / (m + 1 : ℝ) := sum_le_sum fun S hS => by
          refine abs_empiricalMeasure_add_one_real_forall_dvd_and_forall_not_dvd_sub_prod_le
            disjoint_sdiff ?_ m
          rwa [union_sdiff_of_subset (mem_powerset.1 hS)]
    _ = 3 ^ #P / (m + 1 : ℝ) := by
          rw [← sum_div, show (3 : ℝ) = 1 + 2 by norm_num, ← sum_pow_mul_eq_add_pow]
          congr 1
          refine sum_congr rfl fun S hS => ?_
          rw [one_pow, one_mul, card_sdiff_of_subset (mem_powerset.1 hS)]

end Probability

end TauCeti
