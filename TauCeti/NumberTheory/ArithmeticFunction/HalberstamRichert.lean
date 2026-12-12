/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.ArithmeticFunction.EulerProduct
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Factorization.PrimePow
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.NumberTheory.SumPrimePow
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.ArithmeticFunction.Misc

/-!
# An upper mean bound from growth along prime powers

For the general growth estimate we expand the logarithm with the von Mangoldt function.
For a product over distinct primes the growth hypothesis can fail when K < 1. Instead
we remove each prime's full power and charge its whole logarithm to the remaining weight.
The contribution from higher powers stays linear in the cutoff.

This is a Halberstam–Richert type estimate. For background see H. Halberstam and
H.-E. Richert, *On a result of R. R. Hall*, J. Number Theory 11 (1979), 76–89.
-/

open Finset Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.zeta

namespace TauCeti.ArithmeticFunction

private theorem log_mul_sum_le_of_log_sum_le {f : ℕ → ℝ} {K : ℝ} {N : ℕ}
    (hf : ∀ n, 0 < n → 0 ≤ f n)
    (hs : ∑ n ∈ Ioc 0 N, Real.log n * f n ≤
      K * (Real.log 4 + 4) * N * ∑ n ∈ Ioc 0 N, f n / n) :
    Real.log N * (∑ n ∈ Ioc 0 N, f n) ≤
      (1 + K * (Real.log 4 + 4)) * N * ∑ n ∈ Ioc 0 N, f n / n := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ((N : ℝ) * (f n / n) + Real.log n * f n) := by
      rw [mul_sum]
      refine sum_le_sum fun n hn ↦ ?_
      obtain ⟨hn, hnN⟩ := mem_Ioc.mp hn
      have hN := hn.trans_le hnN
      have hquot : 0 < (N : ℝ) / n := by positivity
      have h := Real.log_le_sub_one_of_pos hquot
      rw [Real.log_div (by positivity) (by positivity)] at h
      have hstep : Real.log N * f n ≤ (N : ℝ) * (f n / n) + Real.log n * f n := by
        have hscale : (N : ℝ) * (f n / n) = N / (n : ℝ) * f n := by ring
        rw [hscale]
        linarith only [mul_le_mul_of_nonneg_right h (hf n hn), hf n hn]
      exact hstep
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      linarith

private theorem inner_sum_le {f : ℕ → ℝ} {K : ℝ} (hf : ∀ n, 0 < n → 0 ≤ f n)
    (hg : ∀ m d, 0 < m → IsPrimePow d → f (m * d) ≤ K * f m)
    (N m : ℕ) (hm : 0 < m) :
    ∑ d ∈ Ioc 0 (N / m), Λ d * f (m * d) ≤
      K * (Real.log 4 + 4) * N * (f m / m) := by
  have hquot : 0 ≤ (N : ℝ) / m := by positivity
  have hc := Chebyshev.psi_le_const_mul_self hquot
  rw [Chebyshev.psi, Nat.floor_div_natCast, Nat.floor_natCast] at hc
  calc
    _ ≤ ∑ d ∈ Ioc 0 (N / m), Λ d * (K * f m) := by
      refine sum_le_sum fun d _ ↦ ?_
      by_cases hd : Λ d = 0
      · simp [hd]
      exact mul_le_mul_of_nonneg_left (hg m d hm (vonMangoldt_ne_zero_iff.mp hd))
        vonMangoldt_nonneg
    _ = (∑ d ∈ Ioc 0 (N / m), Λ d) * (K * f m) := (sum_mul ..).symm
    _ ≤ (Real.log 4 + 4) * ((N : ℝ) / m) * (K * f m) :=
      mul_le_mul_of_nonneg_right hc
        ((hf _ (Nat.mul_pos hm Nat.zero_lt_two)).trans (hg m 2 hm Nat.prime_two.isPrimePow))
    _ = _ := by ring

/-- A Chebyshev bound for weights with uniformly bounded growth under multiplication
by prime powers. Positivity at one and multiplicativity are unnecessary. -/
public theorem log_mul_sum_le_mul_sum_div_of_isPrimePow {f : ℕ → ℝ} {K : ℝ}
    (hf : ∀ n, 0 < n → 0 ≤ f n)
    (hg : ∀ m d, 0 < m → IsPrimePow d → f (m * d) ≤ K * f m) (N : ℕ) :
    Real.log N * (∑ n ∈ Ioc 0 N, f n) ≤
      (1 + K * (Real.log 4 + 4)) * N * ∑ n ∈ Ioc 0 N, f n / n := by
  have hs : ∑ n ∈ Ioc 0 N, Real.log n * f n ≤
      K * (Real.log 4 + 4) * N * ∑ n ∈ Ioc 0 N, f n / n := by
    rw [sum_Ioc_log_mul_eq_sum_sum_vonMangoldt, mul_sum]
    exact sum_le_sum fun m hm ↦ inner_sum_le hf hg N m (mem_Ioc.mp hm).1
  exact log_mul_sum_le_of_log_sum_le hf hs

/-- Weight the logarithmic factorization of n using just its full prime powers, and
bound it by the nonnegative sum over all prime-power divisors. -/
private theorem log_weight_le_sum_divisors {a : ℕ → ℝ} {K : ℝ}
    (ha : ∀ p, Nat.Prime p → a p ∈ Set.Icc 0 K) {n : ℕ} (hn : 0 < n) :
    Real.log n * (∏ p ∈ n.primeFactors, a p) ≤
      ∑ d ∈ n.divisors, (if IsPrimePow d then Real.log d else 0) *
        (K * ∏ p ∈ (n / d).primeFactors, a p) := by
  classical
  let F (d : ℕ) := (if IsPrimePow d then Real.log d else 0) *
    (K * ∏ p ∈ (n / d).primeFactors, a p)
  have hw (m : ℕ) : 0 ≤ ∏ p ∈ m.primeFactors, a p :=
    Finset.prod_nonneg fun p hp ↦ (ha p (Nat.prime_of_mem_primeFactors hp)).1
  have hK : 0 ≤ K := (ha 2 Nat.prime_two).1.trans (ha 2 Nat.prime_two).2
  have hlog : Real.log n = ∑ p ∈ n.primeFactors, Real.log (ordProj[p] n) := by
    have he : (n : ℝ) = ∏ p ∈ n.primeFactors, ((ordProj[p] n : ℕ) : ℝ) := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [he, Real.log_prod (fun p _ ↦ Nat.cast_ne_zero.mpr (Nat.ordProj_pos n p).ne')]
    simp only [Nat.cast_pow]
  have hinj : Set.InjOn (fun p ↦ ordProj[p] n) (↑n.primeFactors : Set ℕ) := by
    intro p hp q hq he
    have hh := congrArg Nat.primeFactors he
    simpa only [Nat.primeFactors_ordProj_of_mem hp, Nat.primeFactors_ordProj_of_mem hq,
      Finset.singleton_inj] using hh
  rw [hlog, Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ n.primeFactors, F (ordProj[p] n) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
      have hpow : IsPrimePow (ordProj[p] n) := (isPrimePow_nat_iff _).mpr
        ⟨p, _, hpp, hpp.factorization_pos_of_dvd hn.ne' hpn, rfl⟩
      rw [Nat.prod_primeFactors_eq_mul_prod_ordCompl a hp]
      simp only [F, ite_eq_left hpow, ← Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ha p hpp).2 (hw _))
        (Real.log_natCast_nonneg _)
    _ = ∑ d ∈ n.primeFactors.image (fun p ↦ ordProj[p] n), F d :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ d ∈ n.divisors, F d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
        exact Nat.mem_divisors.mpr ⟨Nat.ordProj_dvd n p, hn.ne'⟩
      · intro d hd _
        have hdpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn
        have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (hdpos : 1 ≤ d))
        dsimp only [F]
        split_ifs
        · exact mul_nonneg hlogd (mul_nonneg hK (hw _))
        · simp

private theorem log_sum_le_of_primeWeights {a : ℕ → ℝ} {K : ℝ}
    (ha : ∀ p, Nat.Prime p → a p ∈ Set.Icc 0 K) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n * (∏ p ∈ n.primeFactors, a p) ≤
      K * (Real.log 4 + 4) * N * ∑ n ∈ Ioc 0 N, (∏ p ∈ n.primeFactors, a p) / n := by
  let F : ArithmeticFunction ℝ :=
    ⟨fun m ↦ if m = 0 then 0 else K * ∏ p ∈ m.primeFactors, a p, by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun d ↦ if IsPrimePow d then Real.log d else 0, by simp⟩
  have hK : 0 ≤ K := (ha 2 Nat.prime_two).1.trans (ha 2 Nat.prime_two).2
  have hF {m : ℕ} (hm : 0 < m) : F m = K * ∏ p ∈ m.primeFactors, a p := by
    simp only [F, ArithmeticFunction.coe_mk, ite_eq_right hm.ne']
  have hG (d : ℕ) : G d = if IsPrimePow d then Real.log d else 0 := by
    simp only [G, ArithmeticFunction.coe_mk]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (G * F) n := by
      refine sum_le_sum fun n hn ↦ ?_
      have hn' := (mem_Ioc.mp hn).1
      refine (log_weight_le_sum_divisors ha hn').trans_eq ?_
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun d m ↦ G d * F m]
      refine sum_congr rfl fun d hd ↦ ?_
      rw [hF (Nat.div_pos (Nat.le_of_dvd hn' (Nat.mem_divisors.mp hd).1)
        (Nat.pos_of_mem_divisors hd)), hG]
    _ ≤ _ := by
      rw [mul_comm G F, sum_Ioc_mul_eq_sum_sum, mul_sum]
      refine sum_le_sum fun m hm ↦ ?_
      rw [hF (mem_Ioc.mp hm).1]
      simp_rw [hG]
      have hpos : 0 ≤ K * ∏ p ∈ m.primeFactors, a p :=
        mul_nonneg hK (prod_nonneg fun p hp ↦ (ha p (Nat.prime_of_mem_primeFactors hp)).1)
      refine (mul_le_mul_of_nonneg_left (TauCeti.log_primePow_sum_le (N / m)) hpos).trans ?_
      calc
        _ ≤ (K * ∏ p ∈ m.primeFactors, a p) * ((Real.log 4 + 4) * ((N : ℝ) / m)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Nat.cast_div_le ..) (by positivity)) hpos
        _ = _ := by ring

/-- A Halberstam–Richert type upper bound for strongly multiplicative weights.
The prime values can all be below one, or even vanish. -/
public theorem log_mul_sum_prod_primeFactors_le {a : ℕ → ℝ} {K : ℝ}
    (ha : ∀ p, Nat.Prime p → a p ∈ Set.Icc 0 K) (N : ℕ) :
    Real.log N * (∑ n ∈ Ioc 0 N, ∏ p ∈ n.primeFactors, a p) ≤
      (1 + K * (Real.log 4 + 4)) * N * ∏ p ∈ Nat.primesLE N, (1 + a p / (p - 1)) := by
  have hK : 0 ≤ K := (ha 2 Nat.prime_two).1.trans (ha 2 Nat.prime_two).2
  have h := log_mul_sum_le_of_log_sum_le
    (f := fun n ↦ ∏ p ∈ n.primeFactors, a p)
    (fun n _ ↦ prod_nonneg fun p hp ↦ (ha p (Nat.prime_of_mem_primeFactors hp)).1)
    (log_sum_le_of_primeWeights ha N)
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_prod_primeFactors_div_le_prod_primesLE (fun p hp ↦ (ha p hp).1) N) (by positivity))

end TauCeti.ArithmeticFunction
