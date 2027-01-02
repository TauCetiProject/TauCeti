/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PrimeFin
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Data.Nat.Squarefree

/-!
# Rankin's tail bounds for weighted products of primes

Let `P` be a finite set of primes and `w` a nonnegative weight on `P`.
These bounds control the upper tails of the sum of `∏_{p ∣ n} w p`
over the divisors of `∏_{p ∈ P} p`.
They yield both Greaves's bound for Selberg's density sum and the Daboussi–Rivat bounds.

## Main results

* `Finset.sum_powerset_filter_lt_prod_le_exp_mul_prod`: Rankin's bound for the subsets of a
  finite set of natural numbers whose product exceeds a given value, with nonnegative weights.
* `TauCeti.sum_divisors_prod_filter_lt_prod_primeFactors_le_div_rpow`: Rankin's bound for
  nonnegative weights on a finite set of primes.
* `TauCeti.prod_one_add_mul_rpow_le`: the bound for the tilted Euler product of such weights.
* `TauCeti.sum_divisors_prod_filter_lt_prod_primeFactors_le_mul_exp`: the exponential tail bound
  for every admissible parameter `t ≥ 1`.

## References

* R. A. Rankin, *The difference between consecutive prime numbers*, J. London Math. Soc. 13
  (1938), 242–247.
-/

public section

open Finset Real

namespace Finset

/-- **Rankin's trick.** For a finite set `S` of naturals, nonnegative weights `a`, `z ≥ 0` and
`σ ≥ 0`, the sum of `∏_{p ∈ T} a p` over the subsets `T ⊆ S` whose product exceeds `z` is at most
`z^{-σ} ∏_{p ∈ S} (1 + a p p^σ)`, with the powers written through `exp` and `log`. -/
theorem sum_powerset_filter_lt_prod_le_exp_mul_prod (S : Finset ℕ) {a : ℕ → ℝ}
    (ha : ∀ p ∈ S, 0 ≤ a p) {z σ : ℝ} (hz : 0 ≤ z) (hσ : 0 ≤ σ) :
    ∑ T ∈ S.powerset with z < ((∏ p ∈ T, p : ℕ) : ℝ), ∏ p ∈ T, a p ≤
      Real.exp (-(σ * Real.log z)) * ∏ p ∈ S, (1 + a p * Real.exp (σ * Real.log p)) := by
  rw [prod_one_add, mul_sum]
  refine (sum_le_sum fun T hT ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT _ ↦ ?_)
  · obtain ⟨hTS, hzT⟩ := mem_filter.1 hT
    have hT0 : ∀ p ∈ T, (p : ℝ) ≠ 0 := fun p hp h0 ↦ by
      have : ∏ q ∈ T, q = 0 := prod_eq_zero hp (by exact_mod_cast h0)
      rw [this, Nat.cast_zero] at hzT
      exact hz.not_gt hzT
    have hlog : Real.log z ≤ ∑ p ∈ T, Real.log p := by
      rw [← Real.log_prod hT0, ← Nat.cast_prod]
      rcases hz.eq_or_lt with rfl | hz
      · exact Real.log_zero.trans_le (Real.log_natCast_nonneg _)
      · exact Real.log_le_log hz hzT.le
    have hone : 1 ≤ Real.exp (-(σ * Real.log z)) * Real.exp (σ * ∑ p ∈ T, Real.log p) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, mul_left_comm]
    exact le_mul_of_one_le_right (prod_nonneg fun p hp ↦ ha p (mem_powerset.1 hTS hp)) hone
  · exact mul_nonneg (Real.exp_pos _).le
      (prod_nonneg fun p hp ↦ mul_nonneg (ha p (mem_powerset.1 hT hp)) (Real.exp_pos _).le)

end Finset

namespace TauCeti

variable {P : Finset ℕ}

/-- **Rankin's trick** for nonnegative weights `w` on a finite set `P` of primes: for `a ≥ 0`
and `y > 0`, the divisors `n > y` of `∏_{p ∈ P} p` carry a total weight
`∑ ∏_{p ∣ n} w p` of at most `(∏_{p ∈ P} (1 + w p p^a)) / y^a`. -/
theorem sum_divisors_prod_filter_lt_prod_primeFactors_le_div_rpow {w : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ P, 0 ≤ w p) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) :
    ∑ n ∈ (∏ p ∈ P, p).divisors with y < ((n : ℕ) : ℝ), ∏ p ∈ n.primeFactors, w p ≤
      (∏ p ∈ P, (1 + w p * (p : ℝ) ^ a)) / y ^ a := by
  have hconv : ∑ n ∈ (∏ p ∈ P, p).divisors with y < ((n : ℕ) : ℝ),
      ∏ p ∈ n.primeFactors, w p =
        ∑ T ∈ P.powerset with y < ((∏ p ∈ T, p : ℕ) : ℝ), ∏ p ∈ T, w p := by
    rw [sum_filter, sum_filter]
    exact Nat.sum_divisors_prod_eq_sum_powerset_primeFactors hP fun d T ↦
      if y < (d : ℝ) then ∏ p ∈ T, w p else 0
  rw [hconv]
  refine (P.sum_powerset_filter_lt_prod_le_exp_mul_prod hw hy.le ha).trans_eq ?_
  have hprod : ∏ p ∈ P, (1 + w p * exp (a * log p)) =
      ∏ p ∈ P, (1 + w p * (p : ℝ) ^ a) := by
    refine prod_congr rfl fun p hp ↦ ?_
    rw [rpow_def_of_pos (by exact_mod_cast (hP p hp).pos), mul_comm (log _) a]
  rw [hprod, exp_neg, rpow_def_of_pos hy, mul_comm (log y) a, div_eq_inv_mul]

/-- The tilted Euler product over a finite set `P` of natural numbers at most `z`:
for weights `w p ≥ 0`
and every real `a`,
`∏_{p ∈ P} (1 + w p p^a) ≤ (∏_{p ∈ P} (1 + w p))
exp ((S / log z) (exp (a log z) - 1))`,
where `S = ∑_{p ∈ P} w p log p / (1 + w p)`. -/
theorem prod_one_add_mul_rpow_le {w : ℕ → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) ≤ z) (a : ℝ) :
    ∏ p ∈ P, (1 + w p * (p : ℝ) ^ a) ≤
      (∏ p ∈ P, (1 + w p)) *
        exp ((∑ p ∈ P, w p * log p / (1 + w p)) / log z * (exp (a * log z) - 1)) := by
  have key : ∀ p ∈ P, 1 + w p * (p : ℝ) ^ a ≤ (1 + w p) *
      exp (w p / (1 + w p) * (log p / log z) * (exp (a * log z) - 1)) := by
    intro p hp
    by_cases hp1 : 2 ≤ p
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp1
      have hlp : 0 < log p := log_pos (by linarith)
      have hlz : log p ≤ log z := log_le_log (by linarith) (hPz p hp)
      have hL : 0 < log z := hlp.trans_le hlz
      have hrp : (p : ℝ) ^ a = exp (log p / log z * (a * log z)) := by
        rw [rpow_def_of_pos (by linarith)]
        congr 1
        field_simp
      rw [hrp]
      exact one_add_mul_exp_mul_le (hw p hp) (div_nonneg hlp.le hL.le)
        ((div_le_one hL).2 hlz) _
    · have hcases : p = 0 ∨ p = 1 := by omega
      rcases hcases with rfl | rfl
      · simp only [Nat.cast_zero, log_zero, zero_div, mul_zero, zero_mul, exp_zero, mul_one]
        have hpow : (0 : ℝ) ^ a ≤ 1 := by
          rcases eq_or_ne a 0 with rfl | ha
          · simp
          · simp [zero_rpow ha]
        nlinarith [mul_le_mul_of_nonneg_left hpow (hw 0 hp)]
      · simp
  have hsum : ∑ p ∈ P, w p / (1 + w p) * (log p / log z) * (exp (a * log z) - 1) =
      (∑ p ∈ P, w p * log p / (1 + w p)) / log z * (exp (a * log z) - 1) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl fun p _ ↦ by ring
  calc ∏ p ∈ P, (1 + w p * (p : ℝ) ^ a)
      ≤ ∏ p ∈ P, ((1 + w p) * exp (w p / (1 + w p) * (log p / log z) *
          (exp (a * log z) - 1))) := by
        gcongr with p hp
        · exact fun q hq ↦ add_nonneg zero_le_one
            (mul_nonneg (hw q hq) (rpow_nonneg (Nat.cast_nonneg q) a))
        · exact key p hp
    _ = _ := by rw [prod_mul_distrib, ← exp_sum, hsum]

/-- The upper tail of a weighted sum over the divisors of a product of primes. Let `P` be a finite
set of primes at most `z`, and let `w p ≥ 0` for `p ∈ P`. If `1 ≤ t`, `0 < y` and
`t ∑_{p ∈ P} w p log p / (1 + w p) ≤ log y`, then
`∑_{n ∣ ∏ P, n > y} ∏_{p ∣ n} w p ≤ (∏_{p ∈ P} (1 + w p)) exp (-(log y / log z) K t)`,
where `K t = log t - 1 + t⁻¹`. -/
theorem sum_divisors_prod_filter_lt_prod_primeFactors_le_mul_exp {w : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ P, 0 ≤ w p) {z y t : ℝ}
    (hPz : ∀ p ∈ P, (p : ℝ) ≤ z) (ht : 1 ≤ t) (hy : 0 < y)
    (hty : t * ∑ p ∈ P, w p * log p / (1 + w p) ≤ log y) :
    ∑ n ∈ (∏ p ∈ P, p).divisors with y < ((n : ℕ) : ℝ), ∏ p ∈ n.primeFactors, w p ≤
      (∏ p ∈ P, (1 + w p)) * exp (-(log y / log z) * (log t - 1 + t⁻¹)) := by
  by_cases hz : 1 < z
  · have hL : 0 < log z := log_pos hz
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    set S := ∑ p ∈ P, w p * log p / (1 + w p)
    -- Rankin's exponent `a = log t / log z`, so that `z ^ a = t`.
    set a := log t / log z with hadef
    have ha : 0 ≤ a := div_nonneg (log_nonneg ht) hL.le
    have hea : exp (a * log z) = t := by
      rw [hadef, div_mul_cancel₀ _ hL.ne', exp_log ht0]
    have h1 := sum_divisors_prod_filter_lt_prod_primeFactors_le_div_rpow hP hw ha hy
    have h2 := prod_one_add_mul_rpow_le hw hPz a
    rw [hea] at h2
    have hcoef : 0 ≤ 1 - t⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ht)
    have hSt : S * (t - 1) ≤ log y * (1 - t⁻¹) := by
      calc S * (t - 1) = (t * S) * (1 - t⁻¹) := by field_simp
        _ ≤ log y * (1 - t⁻¹) := mul_le_mul_of_nonneg_right hty hcoef
    have key : S / log z * (t - 1) - a * log y ≤
        -(log y / log z) * (log t - 1 + t⁻¹) := by
      have hdiv := div_le_div_of_nonneg_right hSt hL.le
      have e1 : S / log z * (t - 1) = S * (t - 1) / log z := by ring
      have e2 : log y * (1 - t⁻¹) / log z - a * log y =
          -(log y / log z) * (log t - 1 + t⁻¹) := by
        rw [hadef]
        ring
      rw [e1, ← e2]
      linarith
    calc _ ≤ _ := h1
      _ ≤ _ := div_le_div_of_nonneg_right h2 (rpow_nonneg hy.le _)
      _ = (∏ p ∈ P, (1 + w p)) * exp (S / log z * (t - 1) - a * log y) := by
        rw [rpow_def_of_pos hy, mul_div_assoc, ← exp_sub, mul_comm (log y) a]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.2 key)
        (prod_nonneg fun p hp ↦ by linarith [hw p hp])
  · -- If `z ≤ 1`, then `P` is empty and `y ≥ 1`.
    have hempty : P = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      linarith [hPz p hp]
    subst hempty
    simp only [sum_empty, mul_zero] at hty
    have hy1 : 1 ≤ y := by
      by_contra h
      linarith [log_neg hy (not_le.1 h)]
    have htail : ∑ n ∈ (∏ p ∈ (∅ : Finset ℕ), p).divisors with y < ((n : ℕ) : ℝ),
        ∏ p ∈ n.primeFactors, w p = 0 := by
      refine sum_eq_zero fun n hn ↦ ?_
      simp only [prod_empty, Nat.divisors_one, mem_filter, mem_singleton] at hn
      obtain ⟨rfl, hn⟩ := hn
      simp only [Nat.cast_one] at hn
      linarith
    rw [htail, prod_empty, one_mul]
    exact (exp_pos _).le

end TauCeti
