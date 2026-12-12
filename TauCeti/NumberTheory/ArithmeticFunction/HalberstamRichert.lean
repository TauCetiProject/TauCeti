/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Factorization.PrimePow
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
      have h := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) / n by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have hstep : Real.log N * f n ≤ (N : ℝ) * (f n / n) + Real.log n * f n := by
        rw [show (N : ℝ) * (f n / n) = N / (n : ℝ) * f n by ring]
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
  have hc := Chebyshev.psi_le_const_mul_self
    (show 0 ≤ (N : ℝ) / m by positivity)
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

private theorem prodPrimeFactors_pdiv_id_apply (a : ℕ → ℝ) (n : ℕ) :
    ((prodPrimeFactors a).pdiv (↑ArithmeticFunction.id : ArithmeticFunction ℝ)) n =
      (∏ p ∈ n.primeFactors, a p) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  · rw [pdiv_apply, prodPrimeFactors_apply hn, natCoe_apply, id_apply]

private theorem pdiv_mul_zeta_primePow_le {a : ℕ → ℝ} {p : ℕ}
    (hp : p.Prime) (ha : 0 ≤ a p) (k : ℕ) :
    ((prodPrimeFactors a).pdiv (↑ArithmeticFunction.id : ArithmeticFunction ℝ) * ζ) (p ^ k) ≤
      1 + a p / (p - 1) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp').ne'
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp'
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ']
  simp only [prodPrimeFactors_pdiv_id_apply, pow_zero, Nat.primeFactors_one, prod_empty,
    Nat.cast_one, div_one]
  rw [add_comm]
  apply add_le_add_right
  calc
    _ = ∑ i ∈ range k, (a p / p) * ((p : ℝ)⁻¹) ^ i := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Nat.primeFactors_pow_succ, hp.primeFactors]
      simp [Nat.cast_pow, pow_succ, inv_pow, div_eq_mul_inv, mul_comm, mul_assoc]
    _ = a p / (p - 1) * (1 - ((p : ℝ)⁻¹) ^ k) := by
      rw [← mul_sum, geom_sum_eq hlt.ne]
      rw [show (p : ℝ)⁻¹ - 1 = -(↑p - 1) / p by field_simp; ring]
      field_simp [sub_ne_zero.mpr hp'.ne']
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- The harmonic sum over positive integers up to N is bounded by the product of the
local prime-power sums for any nonnegative choice of weights on the primes. -/
public theorem sum_prod_primeFactors_div_le_prod_primesLE {a : ℕ → ℝ}
    (ha : ∀ p, Nat.Prime p → 0 ≤ a p) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (∏ p ∈ n.primeFactors, a p) / n) ≤
      ∏ p ∈ Nat.primesLE N, (1 + a p / (p - 1)) := by
  let w := (prodPrimeFactors a).pdiv (↑ArithmeticFunction.id : ArithmeticFunction ℝ)
  have hw : w.IsMultiplicative :=
    (IsMultiplicative.prodPrimeFactors a).pdiv isMultiplicative_id.natCast
  have hpos (n : ℕ) : 0 ≤ w n := by
    rw [show w n = _ from prodPrimeFactors_pdiv_id_apply a n]
    exact div_nonneg (prod_nonneg fun p hp ↦ ha p (Nat.prime_of_mem_primeFactors hp))
      (by positivity)
  have hs : Ioc 0 N ⊆ (Nat.lcmUpto N).divisors := by
    intro n hn
    refine Nat.mem_divisors.mpr ⟨?_, Nat.lcmUpto_ne_zero _⟩
    exact Finset.dvd_lcm (f := _root_.id) (mem_Icc.mpr (mem_Ioc.mp hn))
  simp_rw [← prodPrimeFactors_pdiv_id_apply]
  change (∑ n ∈ Ioc 0 N, w n) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ hpos i)).trans ?_
  rw [← coe_mul_zeta_apply, (hw.mul isMultiplicative_zeta.natCast).multiplicative_factorization
    _ (Nat.lcmUpto_ne_zero _), Finsupp.prod, Nat.support_factorization, Nat.primeFactors_lcmUpto]
  refine prod_le_prod₀ (fun p _ ↦ ?_) fun p hp ↦ ?_
  · rw [coe_mul_zeta_apply]
    exact sum_nonneg fun i _ ↦ hpos i
  · exact pdiv_mul_zeta_primePow_le (Nat.prime_of_mem_primesLE hp)
      (ha _ (Nat.prime_of_mem_primesLE hp)) _

private theorem card_composite_primePowers_le (N : ℕ) :
    ((Ioc 0 N).filter (fun n ↦ IsPrimePow n ∧ ¬n.Prime)).card ≤ N.sqrt * Nat.log 2 N := by
  let R := Ioc 0 N.sqrt ×ˢ Ioc 0 (Nat.log 2 N)
  have incl : (Ioc 0 N).filter (fun n ↦ IsPrimePow n ∧ ¬n.Prime) ⊆
      R.image (fun z : ℕ × ℕ ↦ z.1 ^ z.2) := by
    intro n hn
    obtain ⟨hnN,hpow,hcomp⟩ := mem_filter.mp hn
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have h2 : 2 ≤ k := by
      by_contra! h
      have hk1 : k = 1 := by omega
      exact hcomp (by simpa [hk1] using hp)
    have hNk := (mem_Ioc.mp hnN).2
    have hsq : p^2 ≤ p^k := pow_le_pow_right₀ (by exact hp.one_lt.le) h2
    have hbase : 2^k ≤ p^k := by gcongr; exact hp.two_le
    exact mem_image.mpr ⟨(p,k), mem_product.mpr ⟨mem_Ioc.mpr ⟨hp.pos,
      Nat.le_sqrt'.mpr (hsq.trans hNk)⟩, mem_Ioc.mpr ⟨hk,
      Nat.le_log_of_pow_le (by decide : 1 < 2) (hbase.trans hNk)⟩⟩, rfl⟩
  exact ((card_le_card incl).trans card_image_le).trans_eq (by simp [R])

private theorem log_sq_le_sqrt {x : ℝ} (hx : 0 < x) (hlog : 0 ≤ log x) :
    log x ^ 2 ≤ (8/3 : ℝ) * √x := by
  let y := √(√x)
  have hy : 0 < y := by dsimp [y]; positivity
  have hc : log (5/2 : ℝ) ≤ 1 :=
    (log_le_iff_le_exp (by norm_num)).mpr (by linarith [exp_one_gt_d9])
  have ht := log_le_sub_one_of_pos (show 0 < y / (5/2 : ℝ) by positivity)
  rw [log_div hy.ne' (by norm_num)] at ht
  have hly : log y = log x / 4 := by
    dsimp [y]
    rw [log_sqrt (sqrt_nonneg _), log_sqrt hx.le]
    ring
  have hb : log x ≤ 8/5 * y := by linarith
  have hsq := mul_self_le_mul_self hlog hb
  have hy2 : y ^ 2 = √x := Real.sq_sqrt (sqrt_nonneg _)
  nlinarith [sqrt_nonneg x]

private theorem composite_log_budget {N : ℕ} (hN : N ≠ 0) :
    (N.sqrt : ℝ) * (Nat.log 2 N : ℕ) * log N ≤ 4 * N := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hl := log_natCast_nonneg N
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hl₂ : (2/3 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hk : (Nat.log 2 N : ℕ) ≤ (3/2 : ℝ) * log N := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]
  have hs : (N.sqrt : ℝ) ≤ √(N:ℝ) := by
    have hsq : (N.sqrt : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    nlinarith [Real.sq_sqrt hpos.le, Real.sqrt_nonneg (N:ℝ), Nat.cast_nonneg (α := ℝ) N.sqrt]
  calc
    _ ≤ √(N:ℝ) * ((3/2 : ℝ) * log N) * log N := by gcongr
    _ = (3/2 : ℝ) * √(N:ℝ) * (log N)^2 := by ring
    _ ≤ (3/2 : ℝ) * √(N:ℝ) * ((8/3 : ℝ) * √(N:ℝ)) := by
      gcongr
      exact log_sq_le_sqrt hpos hl
    _ = _ := by nlinarith [Real.sq_sqrt hpos.le]

/-- The sum of log n over all prime powers up to N grows at most linearly. -/
public theorem log_primePow_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, if IsPrimePow n then Real.log n else 0) ≤ (Real.log 4 + 4) * N := by
  classical
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  let C := (Ioc 0 N).filter (fun n ↦ IsPrimePow n ∧ ¬n.Prime)
  have hsum : (∑ n ∈ Ioc 0 N, if IsPrimePow n then log n else 0) =
      Chebyshev.theta N + ∑ n ∈ C, log n := by
    simp only [Chebyshev.theta, Nat.floor_natCast, C, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hp : n.Prime
    · simp [hp, hp.isPrimePow]
    · simp [hp]
  have hc : (C.card : ℝ) ≤ (N.sqrt : ℝ) * (Nat.log 2 N : ℕ) := by
    exact_mod_cast card_composite_primePowers_le N
  have hcomp : ∑ n ∈ C, log n ≤ 4 * (N:ℝ) := calc
    _ ≤ ∑ _n ∈ C, log N := sum_le_sum fun n hn ↦
      Real.log_le_log (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hn).1).1)
        (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hn).1).2)
    _ = C.card * log N := by simp [nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N)).trans (composite_log_budget hN)
  rw [hsum, add_mul]
  exact add_le_add (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)) hcomp

private theorem fullPower_factors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (ordProj[p] n).primeFactors = {p} := by
  obtain ⟨hpp, hpn, hn⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.primeFactors_prime_pow (hpp.factorization_pos_of_dvd hn hpn).ne' hpp

private theorem fullPower_weight (a : ℕ → ℝ) {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (∏ v ∈ n.primeFactors, a v) = a p * ∏ v ∈ (ordCompl[p] n).primeFactors, a v := by
  obtain ⟨hpp, _, hn⟩ := Nat.mem_primeFactors.mp hp
  have hsplit := Nat.primeFactors_mul (Nat.ordProj_pos n p).ne' (Nat.ordCompl_pos p hn).ne'
  rw [Nat.ordProj_mul_ordCompl_eq_self, fullPower_factors hp] at hsplit
  have hnot : p ∉ (ordCompl[p] n).primeFactors :=
    fun h ↦ Nat.not_dvd_ordCompl hpp hn (Nat.dvd_of_mem_primeFactors h)
  rw [hsplit, Finset.singleton_union, Finset.prod_insert hnot]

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
    simpa only [fullPower_factors hp, fullPower_factors hq, Finset.singleton_inj] using hh
  rw [hlog, Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ n.primeFactors, F (ordProj[p] n) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
      have hpow : IsPrimePow (ordProj[p] n) := (isPrimePow_nat_iff _).mpr
        ⟨p, _, hpp, hpp.factorization_pos_of_dvd hn.ne' hpn, rfl⟩
      rw [fullPower_weight a hp]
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
  have hF {m : ℕ} (hm : 0 < m) : F m = K * ∏ p ∈ m.primeFactors, a p :=
    ite_eq_right hm.ne'
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (G * F) n := by
      refine sum_le_sum fun n hn ↦ ?_
      have hn' := (mem_Ioc.mp hn).1
      refine (log_weight_le_sum_divisors ha hn').trans_eq ?_
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun d m ↦ G d * F m]
      refine sum_congr rfl fun d hd ↦ ?_
      rw [hF (Nat.div_pos (Nat.le_of_dvd hn' (Nat.mem_divisors.mp hd).1)
        (Nat.pos_of_mem_divisors hd))]
      rfl
    _ ≤ _ := by
      rw [mul_comm G F, sum_Ioc_mul_eq_sum_sum, mul_sum]
      refine sum_le_sum fun m hm ↦ ?_
      rw [hF (mem_Ioc.mp hm).1]
      have hpos : 0 ≤ K * ∏ p ∈ m.primeFactors, a p :=
        mul_nonneg hK (prod_nonneg fun p hp ↦ (ha p (Nat.prime_of_mem_primeFactors hp)).1)
      refine (mul_le_mul_of_nonneg_left (log_primePow_sum_le (N / m)) hpos).trans ?_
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
