/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.ArithmeticProbability.RepeatedFactors
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import TauCeti.Analysis.PSeries
import TauCeti.Data.Nat.Factorization.FilterPowDvd
import TauCeti.NumberTheory.ArithmeticFunction.RepeatedFactors

/-!
# Exponential and fixed moments of the repeated-factor excess

For `m : ℕ` put `N = m + 1` and let `μ_N = empiricalMeasure (· + 1) m` be the uniform probability
measure on `{1, ..., N}`. Put `D(n) = Ω n - ω n`, the number of repeated prime factors of `n`.
This file proves that `D` has an exponential moment under `μ_N` bounded independently of `N`:
`∫ exp (log (3 / 2) * D) ∂μ_N ≤ exp 2`. The mean of `D`, at most `1 - 1 / N`, only gives the
Markov tail `μ_N {t ≤ D} ≤ (1 - 1 / N) / t`; the exponential moment gives an exponential tail
and bounds every fixed moment of `D`, with constants independent of `N`.

The proof is a finite Euler product bound. For `a ≥ 1` and `0 < n ≤ N`, the weight
`a ^ D(n)` is the product over the primes `p ≤ N` of `a ^ (v_p(n) - 1)`, and each factor has the
finite geometric expansion `1 + ∑_{2 ≤ j ≤ N} 1_{p ^ j ∣ n} (a - 1) a ^ (j - 2)` into nonnegative
terms. Multiplying out, each term is a nonnegative weight times the indicator that the product of
the chosen prime powers divides `n`, and that event has probability at most the reciprocal of the
product. Reassembling the product gives
`∫ a ^ D ∂μ_N ≤ ∏_{p ≤ N prime} (1 + ∑_{2 ≤ j ≤ N} (a - 1) a ^ (j - 2) / p ^ j)`.
No independence of the divisibility events is used, and no infinite product appears.

For `a = 3 / 2` and `p ≥ 2` the local sum is at most `2 / p ^ 2`, by a geometric series with ratio
`3 / (2 p) ≤ 3 / 4`. Since `∑_{p ≥ 2} 1 / p ^ 2 ≤ 1`, every such product is at most `exp 2`.
The base `3 / 2` matters: at base `2` the local ratio at `p = 2` is `1` and the local sums are
unbounded in `N`.

## Main statements

All names are in the namespace `TauCeti.Probability`.

* `integral_empiricalMeasure_add_one_pow_cardFactors_sub_cardDistinctFactors_le_prod`: the finite
  Euler bound for `∫ a ^ D ∂μ_N`, `a ≥ 1`.
* `prod_one_add_sum_Icc_two_three_halves_pow_div_pow_le_exp_two`: the Euler products at
  `a = 3 / 2` over any finite set of primes are at most `exp 2`.
* `integral_empiricalMeasure_add_one_exp_mul_cardFactors_sub_cardDistinctFactors_le`:
  `∫ exp (log (3 / 2) * D) ∂μ_N ≤ exp 2`.
* `integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_pow_le`:
  `∫ |D| ^ k ∂μ_N ≤ exp 2 * k! / log (3 / 2) ^ k`.
* `empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le_exp`:
  `μ_N {u ≤ D} ≤ exp (2 - log (3 / 2) * u)` for every real `u`.
* `integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_pow_le`:
  `∫ |D / s| ^ k ∂μ_N ≤ exp 2 * k! / (log (3 / 2) ^ k * s ^ k)` for `s ≥ 0`.

## References

* T. Tao, *254A, Notes 1: Elementary multiplicative number theory*, web exposition,
  23 November 2014, Section 4, Exercise 46.
-/

public section

noncomputable section

open MeasureTheory Finset ArithmeticFunction Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega Nat

namespace TauCeti

namespace Probability

/-- Splitting off the exponent `0` from a sum over `insert 0 (Icc 2 N)`, where the weight of `0`
is `1` and the weight of `j ≥ 2` is `g j`. -/
private lemma sum_insert_zero_Icc_two_ite (N : ℕ) (g h : ℕ → ℝ) (h0 : h 0 = 1) :
    ∑ j ∈ insert 0 (Icc 2 N), (if j = 0 then 1 else g j) * h j =
      1 + ∑ j ∈ Icc 2 N, g j * h j := by
  rw [sum_insert (by simp), h0]
  simp only [↓reduceIte, mul_one, add_right_inj]
  refine sum_congr rfl fun j hj => ?_
  simp [show j ≠ 0 by have := (mem_Icc.1 hj).1; omega]

/-- For a set `P` of primes and exponents `x p`, the probability that every `p ^ x p` divides the
sample is at most `∏_{p ∈ P} 1 / p ^ x p`, since these prime powers are pairwise coprime. -/
private lemma inv_add_one_mul_sum_range_ite_forall_pow_dvd_le {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (m : ℕ) (x : P → ℕ) :
    (m + 1 : ℝ)⁻¹ * ∑ k ∈ range (m + 1),
        (if ∀ i ∈ (univ : Finset P), (i : ℕ) ^ x i ∣ k + 1 then (1 : ℝ) else 0) ≤
      ∏ i : P, (((i : ℕ) : ℝ) ^ x i)⁻¹ := by
  have hcop : Set.Pairwise (univ : Finset P) (Nat.Coprime.onFun fun i : P => (i : ℕ) ^ x i) :=
    fun i _ j _ hij =>
      Nat.coprime_pow_primes _ _ (hP i i.property) (hP j j.property) (Subtype.coe_injective.ne hij)
  simp_rw [← Finset.lcm_dvd_iff]
  rw [sum_range_ite_dvd_add_one, inv_mul_eq_div, ← empiricalMeasure_add_one_real_dvd,
    Finset.lcm_eq_prod hcop]
  refine (empiricalMeasure_add_one_real_dvd_le_inv m _).trans_eq ?_
  rw [Nat.cast_prod, ← prod_inv_distrib]
  simp

/-- **Finite Euler bound for the excess exponential.** For `a ≥ 1`, under the uniform probability
measure on `{1, ..., N}`, the mean of `a ^ (Ω n - ω n)` (natural subtraction) is at most
`∏_{p ≤ N prime} (1 + ∑_{2 ≤ j ≤ N} (a - 1) a ^ (j - 2) / p ^ j)`. -/
theorem integral_empiricalMeasure_add_one_pow_cardFactors_sub_cardDistinctFactors_le_prod (m : ℕ)
    {a : ℝ} (ha : 1 ≤ a) :
    ∫ n, a ^ (Ω n - ω n) ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤
      ∏ p ∈ (m + 1).primesLE, (1 + ∑ j ∈ Icc 2 (m + 1), (a - 1) * a ^ (j - 2) / (p : ℝ) ^ j) := by
  set P := (m + 1).primesLE
  set S := insert 0 (Icc 2 (m + 1))
  -- the weight of the exponent `j` in the expansion of a local factor
  set w : ℕ → ℝ := fun j => if j = 0 then 1 else (a - 1) * a ^ (j - 2) with hw
  have hw0 (j : ℕ) : 0 ≤ w j := by
    simp only [hw]
    split_ifs
    · exact zero_le_one
    · exact mul_nonneg (sub_nonneg.2 ha) (pow_nonneg (by linarith) _)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primesLE hp
  -- multiply out the local geometric expansions at a sampled integer `n = k + 1 ≤ N`
  have hexp (k : ℕ) (hk : k ∈ range (m + 1)) : a ^ (Ω (k + 1) - ω (k + 1)) =
      ∑ x ∈ Fintype.piFinset fun _ : P => S,
        ∏ i : P, (if (i : ℕ) ^ x i ∣ k + 1 then w (x i) else 0) := by
    have hkN : k + 1 ≤ m + 1 := Nat.add_one_le_of_lt (mem_range.1 hk)
    rw [pow_cardFactors_sub_cardDistinctFactors_eq_prod (fun p hp => Nat.mem_primesLE.2
      ⟨(Nat.le_of_mem_primeFactors hp).trans hkN, Nat.prime_of_mem_primeFactors hp⟩),
      ← prod_coe_sort,
      ← prod_univ_sum (fun _ : P => S) fun (i : P) j => if (i : ℕ) ^ j ∣ k + 1 then w j else 0]
    refine prod_congr rfl fun i _ => ?_
    rw [← Nat.one_add_sum_Icc_two_ite_pow_dvd_mul_pow (hP i i.property) k.add_one_ne_zero
      ((Nat.factorization_lt _ k.add_one_ne_zero).le.trans hkN)]
    have := sum_insert_zero_Icc_two_ite (m + 1) (fun j => (a - 1) * a ^ (j - 2))
      (fun j => if (i : ℕ) ^ j ∣ k + 1 then 1 else 0) (by simp)
    simp only [mul_ite, mul_one, mul_zero] at this
    exact this.symm
  calc ∫ n, a ^ (Ω n - ω n) ∂(empiricalMeasure (· + 1) m : Measure ℕ)
      = ∑ x ∈ Fintype.piFinset (fun _ : P => S), (∏ i : P, w (x i)) * ((m + 1 : ℝ)⁻¹ *
          ∑ k ∈ range (m + 1),
            (if ∀ i ∈ (univ : Finset P), (i : ℕ) ^ x i ∣ k + 1 then (1 : ℝ) else 0)) := by
        rw [integral_empiricalMeasure_add_one, smul_eq_mul, sum_congr rfl hexp, sum_comm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp_rw [prod_ite_zero, ← mul_boole _ (∏ i : P, w (x i)), ← mul_sum]
        ring_nf
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : P => S), ∏ i : P, w (x i) * (((i : ℕ) : ℝ) ^ x i)⁻¹ := by
        refine sum_le_sum fun x _ => ?_
        rw [prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left
          (inv_add_one_mul_sum_range_ite_forall_pow_dvd_le hP m x) (prod_nonneg fun i _ => hw0 _)
    _ = ∏ p ∈ P, (1 + ∑ j ∈ Icc 2 (m + 1), (a - 1) * a ^ (j - 2) / (p : ℝ) ^ j) := by
        rw [← prod_univ_sum (fun _ : P => S) fun (i : P) j => w j * (((i : ℕ) : ℝ) ^ j)⁻¹]
        refine (prod_coe_sort P fun p : ℕ => ∑ j ∈ S, w j * ((p : ℝ) ^ j)⁻¹).trans
          (prod_congr rfl fun p _ => ?_)
        simp_rw [div_eq_mul_inv]
        exact sum_insert_zero_Icc_two_ite (m + 1) _ (fun j => ((p : ℝ) ^ j)⁻¹) (by simp)

/-- For `p ≠ 1`, the local repeated-factor Euler sum at base `3 / 2` is at most `2 / p ^ 2`, for
every cutoff `N`. For `p ≥ 2` this is a geometric series with ratio `3 / (2 p) ≤ 3 / 4`. -/
private lemma sum_Icc_two_three_halves_pow_div_pow_le {p : ℕ} (hp : p ≠ 1) (N : ℕ) :
    ∑ j ∈ Icc 2 N, 2⁻¹ * (3 / 2 : ℝ) ^ (j - 2) / (p : ℝ) ^ j ≤ 2 / (p : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [sum_eq_zero fun j hj => by
      rw [Nat.cast_zero, zero_pow (by have := (mem_Icc.1 hj).1; omega), div_zero]]
    simp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hp' : (p : ℝ) ≠ 0 := by positivity
  set r : ℝ := 3 / (2 * p) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]
    linarith
  have hterm (j : ℕ) (hj : j ∈ Icc 2 N) :
      2⁻¹ * (3 / 2 : ℝ) ^ (j - 2) / (p : ℝ) ^ j = 2 / 9 * r ^ j := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by have := (mem_Icc.1 hj).1; omega⟩
    rw [Nat.add_sub_cancel, hr]
    simp only [div_pow, mul_pow, pow_add]
    field_simp
    ring
  calc ∑ j ∈ Icc 2 N, 2⁻¹ * (3 / 2 : ℝ) ^ (j - 2) / (p : ℝ) ^ j
      = 2 / 9 * ∑ j ∈ Ico 2 (N + 1), r ^ j := by
        rw [Finset.Ico_add_one_right_eq_Icc, mul_sum]
        exact sum_congr rfl hterm
    _ ≤ 2 / 9 * (r ^ 2 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr1) (by norm_num)
    _ ≤ 2 / (p : ℝ) ^ 2 := by
        have h2 : (1 - r) * (2 * p) = 2 * p - 3 := by
          rw [hr]
          field_simp
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), hr]
        rw [div_pow]
        field_simp
        nlinarith [h2]

/-- **Uniform bound for the excess Euler products.** For every finite set `P` of natural numbers
not containing `1` (in particular every finite set of primes) and every cutoff `N`, the product
`∏_{p ∈ P} (1 + ∑_{2 ≤ j ≤ N} (1 / 2) (3 / 2) ^ (j - 2) / p ^ j)` is at most `exp 2`. -/
theorem prod_one_add_sum_Icc_two_three_halves_pow_div_pow_le_exp_two {P : Finset ℕ} (hP : 1 ∉ P)
    (N : ℕ) :
    ∏ p ∈ P, (1 + ∑ j ∈ Icc 2 N, 2⁻¹ * (3 / 2 : ℝ) ^ (j - 2) / (p : ℝ) ^ j) ≤ exp 2 := by
  have hp1 (p : ℕ) (hp : p ∈ P) : p ≠ 1 := fun h => hP (h ▸ hp)
  -- `∑_{p ∈ P} 1 / p ^ 2 ≤ 1`, the term `p = 0` being `0`
  have hsum : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ = ∑ p ∈ P with 1 < p, ((p : ℝ) ^ 2)⁻¹ :=
          (sum_filter_of_ne fun p hp h => by
            have : p ≠ 0 := by rintro rfl; simp at h
            have := hp1 p hp
            omega).symm
      _ ≤ 2 / ((1 : ℕ) + 1) := sum_inv_sq_le_two_div_of_forall_lt fun p hp => (mem_filter.1 hp).2
      _ = 1 := by norm_num
  calc ∏ p ∈ P, (1 + ∑ j ∈ Icc 2 N, 2⁻¹ * (3 / 2 : ℝ) ^ (j - 2) / (p : ℝ) ^ j)
      ≤ ∏ p ∈ P, (1 + 2 / (p : ℝ) ^ 2) :=
        prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (sum_nonneg fun j _ => by positivity))
          fun p hp => add_le_add_right (sum_Icc_two_three_halves_pow_div_pow_le (hp1 p hp) N) 1
    _ ≤ exp (∑ p ∈ P, 2 / (p : ℝ) ^ 2) := prod_one_add_le_exp_sum P fun p => by positivity
    _ ≤ exp 2 := by
        rw [exp_le_exp]
        simp_rw [div_eq_mul_inv]
        rw [← mul_sum]
        linarith

/-- **Exponential moment of the excess.** Under the uniform probability measure on
`{1, ..., N}`, the mean of `exp (log (3 / 2) * (Ω n - ω n))` is at most `exp 2`, uniformly in
`N`. -/
theorem integral_empiricalMeasure_add_one_exp_mul_cardFactors_sub_cardDistinctFactors_le (m : ℕ) :
    ∫ n, exp (log (3 / 2) * ((Ω n : ℝ) - ω n)) ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤
      exp 2 := by
  have h (n : ℕ) : exp (log (3 / 2) * ((Ω n : ℝ) - ω n)) = (3 / 2 : ℝ) ^ (Ω n - ω n) := by
    rw [← Nat.cast_sub (cardDistinctFactors_le_cardFactors n), mul_comm, exp_natCast_mul,
      exp_log (by norm_num)]
  simp_rw [h]
  refine (integral_empiricalMeasure_add_one_pow_cardFactors_sub_cardDistinctFactors_le_prod m
    (by norm_num)).trans ?_
  have := prod_one_add_sum_Icc_two_three_halves_pow_div_pow_le_exp_two (P := (m + 1).primesLE)
    (fun h => Nat.not_prime_one (Nat.prime_of_mem_primesLE h)) (m + 1)
  simp_rw [show (3 / 2 : ℝ) - 1 = 2⁻¹ by norm_num]
  exact this

/-- **Fixed moments of the excess.** Under the uniform probability measure on `{1, ..., N}`, the
`k`-th absolute moment of `Ω n - ω n` is at most `exp 2 * k! / log (3 / 2) ^ k`, uniformly in
`N`. -/
theorem integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_pow_le
    (m k : ℕ) :
    ∫ n, |(Ω n : ℝ) - ω n| ^ k ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤
      exp 2 * k ! / log (3 / 2) ^ k := by
  have ht : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)
  -- pointwise, `D ^ k ≤ k! / t ^ k * exp (t D)` for `t = log (3 / 2)`
  have hpt (n : ℕ) : |(Ω n : ℝ) - ω n| ^ k ≤
      k ! / log (3 / 2) ^ k * exp (log (3 / 2) * ((Ω n : ℝ) - ω n)) := by
    have hD := natCast_cardFactors_sub_natCast_cardDistinctFactors_nonneg (R := ℝ) n
    have h := pow_div_factorial_le_exp _ (mul_nonneg ht.le hD) k
    rw [mul_pow, div_le_iff₀ (by positivity)] at h
    rw [abs_of_nonneg hD, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc ∫ n, |(Ω n : ℝ) - ω n| ^ k ∂(empiricalMeasure (· + 1) m : Measure ℕ)
      ≤ ∫ n, k ! / log (3 / 2) ^ k * exp (log (3 / 2) * ((Ω n : ℝ) - ω n))
          ∂(empiricalMeasure (· + 1) m : Measure ℕ) :=
        integral_mono (integrable_empiricalMeasure _) (integrable_empiricalMeasure _) hpt
    _ = k ! / log (3 / 2) ^ k * ∫ n, exp (log (3 / 2) * ((Ω n : ℝ) - ω n))
          ∂(empiricalMeasure (· + 1) m : Measure ℕ) := integral_const_mul _ _
    _ ≤ k ! / log (3 / 2) ^ k * exp 2 := mul_le_mul_of_nonneg_left
        (integral_empiricalMeasure_add_one_exp_mul_cardFactors_sub_cardDistinctFactors_le m)
        (by positivity)
    _ = exp 2 * k ! / log (3 / 2) ^ k := by ring

/-- **Exponential tail of the excess.** Under the uniform probability measure on `{1, ..., N}`,
the probability of `u ≤ Ω n - ω n` is at most `exp (2 - log (3 / 2) * u)`, for every real `u`. -/
theorem empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le_exp (m : ℕ)
    (u : ℝ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | u ≤ (Ω n : ℝ) - ω n} ≤
      exp (2 - log (3 / 2) * u) := by
  have ht : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)
  have hset : {n : ℕ | u ≤ (Ω n : ℝ) - ω n} =
      {n | exp (log (3 / 2) * u) ≤ exp (log (3 / 2) * ((Ω n : ℝ) - ω n))} := by
    ext n
    simp only [Set.mem_ofPred_eq, exp_le_exp, mul_le_mul_iff_right₀ ht]
  rw [hset, exp_sub, le_div_iff₀' (exp_pos _)]
  exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (exp_pos _).le)
    (integrable_empiricalMeasure _) _).trans
    (integral_empiricalMeasure_add_one_exp_mul_cardFactors_sub_cardDistinctFactors_le m)

/-- **Scaled moments of the excess.** Under the uniform probability measure on `{1, ..., N}`, for
`s ≥ 0` the `k`-th absolute moment of `(Ω n - ω n) / s` is at most
`exp 2 * k! / (log (3 / 2) ^ k * s ^ k)`, uniformly in `N`. -/
theorem integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_pow_le
    (m k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ n, |((Ω n : ℝ) - ω n) / s| ^ k ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤
      exp 2 * k ! / (log (3 / 2) ^ k * s ^ k) := by
  simp_rw [abs_div, abs_of_nonneg hs, div_pow]
  rw [integral_div, ← div_div]
  exact div_le_div_of_nonneg_right
    (integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_pow_le m k)
    (pow_nonneg hs k)

end Probability

end TauCeti
