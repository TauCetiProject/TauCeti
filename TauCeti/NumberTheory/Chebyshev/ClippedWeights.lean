/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.Algebra.Order.BigOperators.Sum.ClippedPower
import TauCeti.Data.Nat.Prime.Finset
import TauCeti.NumberTheory.Chebyshev.LogFactorial

/-!
# Clipped von Mangoldt weights

The weight `Λ(n) min(1, y/n)` arises in truncating the first Riesz remainder. Bounds for its
individual prime-power fibers, its higher prime powers and its squared prime weights control
quadratic-twist second moments. The estimates are uniform in the truncation cutoff.
-/

public section

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- For `y ≥ 4`, its logarithm grows by a factor at most `3/2` on each doubling. -/
private theorem log_dyadic_le {y : ℝ} (hy : 4 ≤ y) (k : ℕ) :
    log ((2 : ℝ) ^ k * y) ≤ log y * (3 / 2 : ℝ) ^ k := by
  have hlog : 2 * log 2 ≤ log y := by
    calc
      2 * log 2 = log ((2 : ℝ) ^ (2 : ℕ)) := by rw [log_pow]; norm_num
      _ ≤ log y := log_le_log (by norm_num) (by norm_num; exact hy)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (2 : ℝ), mul_assoc, log_mul two_ne_zero (by positivity), pow_succ]
    have hk : log y ≤ log y * (3 / 2 : ℝ) ^ k := by
      exact le_mul_of_one_le_right (log_nonneg (by linarith)) (one_le_pow₀ (by norm_num))
    linarith

/-- The von Mangoldt mass up to `t` on a single prime-power fiber is at most `log t`. -/
theorem sum_vonMangoldt_filter_minFac_le_log {S : Finset ℕ} {p : ℕ} (hp : p.Prime)
    {t : ℝ} (ht : 1 ≤ t) (hS : ∀ n ∈ S, (n : ℝ) ≤ t ∧ n.minFac = p ∧ IsPrimePow n) :
    ∑ n ∈ S, Λ n ≤ log t := by
  classical
  have ht₀ : 0 ≤ t := by linarith
  have hinj : Set.InjOn (fun n : ℕ ↦ n.factorization p) (↑S : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨-, ha', ha''⟩ := hS a ha
    obtain ⟨-, hb', hb''⟩ := hS b hb
    rw [← ha''.minFac_pow_factorization_eq, ← hb''.minFac_pow_factorization_eq, ha', hb']
    exact congrArg (fun k ↦ p ^ k) hab
  have hmem (n : ℕ) (hn : n ∈ S) : n.factorization p ∈ Icc 1 (p.log ⌊t⌋₊) := by
    obtain ⟨hnt, hnp, hpp⟩ := hS n hn
    have heq : p ^ n.factorization p = n := by
      simpa only [hnp] using hpp.minFac_pow_factorization_eq
    have hle : p ^ n.factorization p ≤ ⌊t⌋₊ := heq.symm ▸ Nat.le_floor hnt
    refine mem_Icc.mpr ⟨?_, Nat.le_log_of_pow_le hp.one_lt hle⟩
    by_contra! h
    have hz : n.factorization p = 0 := by omega
    exact hpp.ne_one (by simpa [hz] using heq.symm)
  have hcard := card_le_card_of_injOn (fun n : ℕ ↦ n.factorization p) hmem hinj
  have hpc : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpow : (p : ℝ) ^ p.log ⌊t⌋₊ ≤ t := by
    have hfloor : 1 ≤ ⌊t⌋₊ := Nat.le_floor (n := 1) (by simpa using ht)
    have hf : ⌊t⌋₊ ≠ 0 := by omega
    exact (by exact_mod_cast Nat.pow_log_le_self p hf : (p : ℝ) ^ p.log ⌊t⌋₊ ≤ ⌊t⌋₊).trans
      (Nat.floor_le ht₀)
  calc
    ∑ n ∈ S, Λ n = (S.card : ℝ) * log p := by
      calc
        _ = ∑ _n ∈ S, log p := sum_congr rfl fun n hn ↦ by
          simp [ArithmeticFunction.vonMangoldt_apply, (hS n hn).2.1, (hS n hn).2.2]
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (p.log ⌊t⌋₊ : ℝ) * log p := by
      have hcard' : S.card ≤ p.log ⌊t⌋₊ := by simpa using hcard
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard') (log_nonneg hpc.le)
    _ ≤ log t := by rw [← log_pow]; exact log_le_log (by positivity) hpow

/-- The clipped von Mangoldt mass at a single prime is at most `7 log y`, regardless of the
truncation of its powers. -/
theorem sum_vonMangoldt_mul_min_div_filter_minFac_le {S : Finset ℕ} {p : ℕ} (hp : p.Prime)
    {y : ℝ} (hy : 4 ≤ y) (hS : ∀ n ∈ S, n.minFac = p ∧ IsPrimePow n) :
    ∑ n ∈ S, Λ n * min 1 (y / n) ≤ 7 * log y := by
  have h := S.sum_mul_min_div_pow_le_of_dyadic (F := ℝ) (x := fun n ↦ n) (c := fun n ↦ Λ n)
    (s := 1) (y := y) (A := log y) (r := 3 / 2) (by positivity) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) (by norm_num) (by norm_num) fun k ↦
      (sum_vonMangoldt_filter_minFac_le_log hp
        (by have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k); nlinarith)
        (fun n hn ↦ ⟨(mem_filter.mp hn).2, hS n (mem_filter.mp hn).1⟩)).trans (log_dyadic_le hy k)
  norm_num [pow_one] at h
  linarith

/-- The clipped von Mangoldt mass on higher prime powers is `O(√y)`, uniformly in the finite
set of non-primes being summed. -/
theorem exists_sum_vonMangoldt_mul_min_div_nonprime_le :
    ∃ D > (0 : ℝ), ∀ (S : Finset ℕ) (y : ℝ), 0 < y → (∀ n ∈ S, ¬n.Prime) →
      ∑ n ∈ S, Λ n * min 1 (y / n) ≤ D * √y := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  let D := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨7 * D, mul_pos (by norm_num) hD, fun S y hy hS ↦ ?_⟩
  have h := S.sum_mul_min_div_pow_le_of_dyadic (F := ℝ) (x := fun n ↦ n) (c := fun n ↦ Λ n)
    (s := 1) (y := y) (A := D * √y) (r := 3 / 2) hy (fun _ _ ↦ by positivity)
    (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) (by norm_num) (by norm_num) ?_
  · norm_num [pow_one] at h
    linarith
  intro k
  let t := (2 : ℝ) ^ k * y
  have hm : ∑ n ∈ S.filter (fun n : ℕ ↦ (n : ℝ) ≤ t), Λ n ≤ ψ t - θ t := by
    rw [psi_sub_theta_eq_sum_not_prime, ← sum_filter_of_ne (p := fun n ↦ n ≠ 0) (by
      intro n _ hne
      rintro rfl
      exact hne (by simp))]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    obtain ⟨hn', hn₀⟩ := mem_filter.mp hn
    obtain ⟨hnS, hnt⟩ := mem_filter.mp hn'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn₀, Nat.le_floor hnt⟩, hS n hnS⟩
  have htwo : √2 ≤ 3 / 2 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg (2 : ℝ)]
  refine hm.trans ((hC t).trans ?_)
  dsimp [t]
  rw [sqrt_mul (show 0 ≤ (2 : ℝ) ^ k by positivity)]
  have hsqrt : √((2 : ℝ) ^ k) = (√2 : ℝ) ^ k := by
    simp only [sqrt_eq_rpow, rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt]
  calc
    C * ((√2 : ℝ) ^ k * √y) ≤ D * ((√2 : ℝ) ^ k * √y) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ D * √y * (3 / 2 : ℝ) ^ k := by
      rw [mul_comm ((√2 : ℝ) ^ k), ← mul_assoc]
      gcongr

/-- The squared clipped prime weights sum to at most `13 log 4 · y log y` over any finite set
of primes. -/
theorem sum_sq_log_mul_min_div_prime_le {S : Finset ℕ} {y : ℝ} (hy : 4 ≤ y)
    (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, (log p * min 1 (y / p)) ^ 2 ≤ 13 * log 4 * y * log y := by
  have h := S.sum_mul_min_div_pow_le_of_dyadic (F := ℝ) (x := fun n ↦ n) (c := fun n ↦ log n ^ 2)
    (s := 2) (y := y) (A := log 4 * y * log y) (r := 3) (by positivity) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ sq_nonneg _) (by norm_num) (by norm_num) ?_
  · simp only [mul_pow]
    norm_num at h
    linarith
  intro k
  let t := (2 : ℝ) ^ k * y
  have ht : 1 ≤ t := by
    dsimp [t]
    calc
      1 ≤ y := by linarith
      _ ≤ (2 : ℝ) ^ k * y := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hq : ∑ p ∈ S.filter (fun p : ℕ ↦ (p : ℝ) ≤ t), log p ≤ θ t := by
    rw [theta_eq_sum_primesLE]
    exact sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨Nat.le_floor (mem_filter.mp hp).2, hS p (mem_filter.mp hp).1⟩)
      (fun p hp _ ↦ log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
  calc
    _ ≤ ∑ p ∈ S.filter (fun p : ℕ ↦ (p : ℝ) ≤ t), log p * log t := by
      refine sum_le_sum fun p hp ↦ ?_
      have hpc : (1 : ℝ) < p := by exact_mod_cast (hS p (mem_filter.mp hp).1).one_lt
      rw [sq]
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (mem_filter.mp hp).2)
        (log_nonneg hpc.le)
    _ ≤ θ t * log t := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hq (log_nonneg ht)
    _ ≤ (log 4 * t) * (log y * (3 / 2 : ℝ) ^ k) :=
      mul_le_mul (theta_le_log4_mul_x (by linarith)) (log_dyadic_le hy k) (log_nonneg ht)
        (by positivity)
    _ = log 4 * y * log y * 3 ^ k := by
      dsimp [t]
      rw [show (3 : ℝ) = 2 * (3 / 2) by norm_num, mul_pow]
      ring

private theorem sum_clipped_fiber_eq_prime_add_nonprime (N p : ℕ)
    (hp : p ∈ (Icc 1 N).filter Nat.Prime) (y : ℝ) :
    ∑ n ∈ (Icc 1 N).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p), Λ n * min 1 (y / n) =
      Λ p * min 1 (y / p) +
        ∑ n ∈ ((Icc 1 N).filter (fun n ↦ IsPrimePow n ∧ ¬n.Prime)).filter
          (fun n ↦ n.minFac = p), Λ n * min 1 (y / n) := by
  obtain ⟨hpI, hp'⟩ := mem_filter.mp hp
  rw [← sum_filter_add_sum_filter_not _ Nat.Prime]
  have hsingle : ((Icc 1 N).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p)).filter Nat.Prime =
      {p} := by
    ext n
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨⟨_, _, h⟩, hn⟩ ↦ hn.minFac_eq.symm.trans h,
      by rintro rfl; exact ⟨⟨hpI, hp'.isPrimePow, hp'.minFac_eq⟩, hp'⟩⟩
  rw [hsingle, sum_singleton]
  congr 1
  simp only [filter_filter]
  congr 1
  ext n
  simp only [mem_filter]
  tauto

/-- The squared masses of the prime-power fibers sum to `O(y log y)`, uniformly in the
truncation. Separate the prime terms before squaring: the combined mass of all higher
powers is already `O(√y)`. -/
theorem exists_sum_sq_vonMangoldt_mul_min_div_fiber_le :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (y : ℝ), 4 ≤ y →
      ∑ p ∈ (Icc 1 N).filter Nat.Prime,
        (∑ n ∈ (Icc 1 N).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p),
          Λ n * min 1 (y / n)) ^ 2 ≤ C * (y * log y) := by
  obtain ⟨D, hD, hnonprime⟩ := exists_sum_vonMangoldt_mul_min_div_nonprime_le
  have hlog₄ : 0 < log 4 := log_pos (by norm_num)
  refine ⟨26 * log 4 + 2 * D ^ 2 / log 4, by positivity, fun N y hy ↦ ?_⟩
  classical
  let S := (Icc 1 N).filter (fun n ↦ IsPrimePow n ∧ ¬n.Prime)
  let P := (Icc 1 N).filter Nat.Prime
  let w (n : ℕ) := Λ n * min 1 (y / n)
  let H (p : ℕ) := ∑ n ∈ S.filter (fun n ↦ n.minFac = p), w n
  have hw (n : ℕ) : 0 ≤ w n := by
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (le_min zero_le_one (div_nonneg (by positivity) (Nat.cast_nonneg _)))
  have hfiber (p : ℕ) (hp : p ∈ P) :
      ∑ n ∈ (Icc 1 N).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p), w n = w p + H p :=
    sum_clipped_fiber_eq_prime_add_nonprime N p hp y
  have hH : ∑ p ∈ P, H p ≤ D * √y := by
    rw [sum_fiberwise_of_maps_to (s := S) (t := P) (g := Nat.minFac) (fun n hn ↦ by
      obtain ⟨hnI, hpp, -⟩ := mem_filter.mp hn
      exact Nat.minFac_mem_filter_prime_Icc hpp.one_lt (mem_Icc.mp hnI).2)]
    exact hnonprime S y (by positivity) fun n hn ↦ (mem_filter.mp hn).2.2
  have hH₂ : ∑ p ∈ P, H p ^ 2 ≤ D ^ 2 * y := by
    refine (sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ sum_nonneg fun n _ ↦ hw n)).trans ?_
    calc
      _ ≤ (D * √y) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sum_nonneg fun n _ ↦ hw n) hH 2
      _ = _ := by rw [mul_pow, sq_sqrt (by positivity)]
  have hp₂ : ∑ p ∈ P, w p ^ 2 ≤ 13 * log 4 * y * log y := by
    refine (sum_congr rfl fun p hp ↦ ?_).le.trans
      (sum_sq_log_mul_min_div_prime_le hy fun p hp ↦ (mem_filter.mp hp).2)
    simp only [w, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 4) hy
  calc
    _ ≤ ∑ p ∈ P, (2 * w p ^ 2 + 2 * H p ^ 2) := by
      refine sum_le_sum fun p hp ↦ ?_
      rw [hfiber p hp]
      nlinarith [sq_nonneg (w p - H p)]
    _ ≤ 2 * (13 * log 4 * y * log y) + 2 * (D ^ 2 * y) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      gcongr
    _ ≤ _ := by
      have h : 1 ≤ log y / log 4 := (le_div_iff₀ hlog₄).mpr (by simpa using hlog)
      have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * D ^ 2 * y by positivity)
      linear_combination h'

/-- The total clipped von Mangoldt weight truncated at `N` is at most `2 y log N`. -/
theorem sum_vonMangoldt_mul_min_div_le (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ n ∈ Icc 1 N, Λ n * min 1 (y / n) ≤ 2 * y * log N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  calc
    _ ≤ ∑ n ∈ Icc 1 N, y * (Λ n / n) := sum_le_sum fun n _ ↦ by
      rw [mul_div_left_comm]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ y * (2 * log N) := by
      rw [← mul_sum]
      have h := sum_vonMangoldt_div_le_two_mul_log
        (x := (N : ℝ)) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
      have hI : Icc 1 N = Ioc 0 N := Icc_add_one_left_eq_Ioc 0 _
      rw [hI]
      exact mul_le_mul_of_nonneg_left (by simpa only [Nat.floor_natCast] using h) hy
    _ = _ := by ring

end Chebyshev
