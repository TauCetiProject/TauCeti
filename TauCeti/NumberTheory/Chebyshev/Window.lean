/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.SelbergSieve.BrunTitchmarsh

/-!
# The von Mangoldt weight of short intervals and multiplicative windows

For real `x` and `y ≥ 0`, the von Mangoldt mass `ψ(x + y) - ψ(x)` of the interval `(x, x + y]` is
at most `log (x + y)` times the number of primes in the interval, plus the contribution
`ψ(x + y) - θ(x + y) = O(√(x + y))` of the proper prime powers. With the Brun–Titchmarsh bound for
the number of primes in an interval this gives the mass of a *multiplicative window*: for each
`c₀ > 0` there is a constant `C` with

`∑_{n ≥ 1, |log (n / m)| ≤ c₀ / T} Λ(n) ≤ C m / T` for all real `T ≥ 1` and `m ≥ T ^ 2`.

The window is the set of `n` with `m e ^ (-c₀ / T) ≤ n ≤ m e ^ (c₀ / T)`, of length comparable to
`m / T ≥ √m`. The sum is over all prime powers. The condition `m ≥ T ^ 2` cannot be dropped: for
`m = 2` and `T` large the window contains `n = 2` of weight `log 2`, while `m / T` tends to `0`.

For `m` below a threshold depending on `c₀` the bound follows from Chebyshev's `ψ(x) = O(x)`. Above
it the interval has length `y ≥ e² m ^ (1 / 4)`, so `log (m e ^ (c₀ / T)) ≤ (4 + c₀) log y` and the
factor `log` lost on each prime is recovered from the Brun–Titchmarsh bound `O(y / log y)`.

## Main results

* `Chebyshev.theta_add_sub_theta_le_log_mul`:
  `θ(x + y) - θ(x) ≤ log (x + y) (π(x + y) - π(x))` for `y ≥ 0`.
* `Chebyshev.exists_psi_add_sub_psi_le`:
  `ψ(x + y) - ψ(x) ≤ log (x + y) (π(x + y) - π(x)) + C √(x + y)` for `y ≥ 0`.
* `TauCeti.exists_sum_vonMangoldt_window_le`: the bound `C m / T` for the von Mangoldt weight of a
  multiplicative window.

## References

* A. Granville, A. J. Harper, K. Soundararajan, *A new proof of Halász's theorem, and its
  consequences*, Compos. Math. 155 (2019), 126–163, Lemma 2.6.
-/

public section

open Finset Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- For `y ≥ 0`, the sum of `log p` over the primes in `(x, x + y]` is at most `log (x + y)` times
their number: `θ(x + y) - θ(x) ≤ log (x + y) (π(x + y) - π(x))`. -/
theorem theta_add_sub_theta_le_log_mul (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    θ (x + y) - θ x ≤
      log (x + y) * ((Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) := by
  have hxy : x ≤ x + y := le_add_of_nonneg_right hy
  have hθ := Nat.sum_primesLE_floor_eq_add_filter_gt (fun p : ℕ ↦ log p) hxy
  have hπ := Nat.sum_primesLE_floor_eq_add_filter_gt (fun _ : ℕ ↦ (1 : ℝ)) hxy
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting] at hπ
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, hθ, add_sub_cancel_left, hπ,
    add_sub_cancel_left]
  calc ∑ p ∈ (Nat.primesLE ⌊x + y⌋₊).filter (fun p : ℕ ↦ x < (p : ℝ)), log p
      ≤ ∑ _p ∈ (Nat.primesLE ⌊x + y⌋₊).filter (fun p : ℕ ↦ x < (p : ℝ)), log (x + y) :=
        sum_le_sum fun p hp ↦ by
          obtain ⟨hpN, hpp⟩ := Nat.mem_primesLE.1 (mem_filter.1 hp).1
          exact log_le_log (Nat.cast_pos.2 hpp.pos) ((Nat.le_floor_iff' hpp.ne_zero).1 hpN)
    _ = log (x + y) * #((Nat.primesLE ⌊x + y⌋₊).filter fun p : ℕ ↦ x < (p : ℝ)) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **The von Mangoldt mass of an interval.** There is an absolute constant `C ≥ 0` such that for
every real `x` and every `y ≥ 0`,
`ψ(x + y) - ψ(x) ≤ log (x + y) (π(x + y) - π(x)) + C √(x + y)`: the primes of `(x, x + y]`
contribute at most `log (x + y)` each, and the proper prime powers up to `x + y` contribute
`ψ(x + y) - θ(x + y) = O(√(x + y))`. -/
theorem exists_psi_add_sub_psi_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 0 ≤ y →
      ψ (x + y) - ψ x ≤
        log (x + y) * ((Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) +
          C * √(x + y) := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun x y hy ↦ ?_⟩
  have h1 := theta_add_sub_theta_le_log_mul x hy
  have h2 := (hC (x + y)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (sqrt_nonneg (x + y)))
  linarith [theta_le_psi x]

end Chebyshev

namespace TauCeti

open Chebyshev

/-- The von Mangoldt weight of the window `|log (n / m)| ≤ δ` is at most the mass
`ψ(m e ^ δ) - ψ(m e ^ (-δ) - 1)` of an interval containing it. -/
private theorem sum_window_le_psi_sub_psi (m : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ n ∈ (Icc 1 ⌊m * exp δ⌋₊).filter (fun n : ℕ ↦ |log (n / m)| ≤ δ), Λ n ≤
      ψ (m * exp δ) - ψ (m * exp (-δ) - 1) := by
  rcases le_or_gt m 0 with hm | hm
  · have hX : m * exp δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm (exp_pos δ).le
    have hY : m * exp (-δ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm (exp_pos (-δ)).le
    rw [Nat.floor_of_nonpos hX, Icc_eq_empty (by norm_num), filter_empty, sum_empty,
      psi_eq_zero_of_le_one (by linarith), psi_eq_zero_of_le_one (by linarith), sub_zero]
  have hfloor : ⌊m * exp (-δ) - 1⌋₊ ≤ ⌊m * exp δ⌋₊ := Nat.floor_mono <| by
    linarith [mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith : -δ ≤ δ)) hm.le]
  have hgt (n : ℕ) (hn : n ∈ (Icc 1 ⌊m * exp δ⌋₊).filter fun n : ℕ ↦ |log (n / m)| ≤ δ) :
      ⌊m * exp (-δ) - 1⌋₊ < n := by
    obtain ⟨hn, hlog⟩ := mem_filter.1 hn
    have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have h1 : exp (-δ) ≤ n / m := (le_log_iff_exp_le (div_pos hn0 hm)).1 (neg_le_of_abs_le hlog)
    rw [le_div_iff₀' hm] at h1
    exact (Nat.floor_lt' (by omega)).2 (by linarith)
  rw [le_sub_iff_add_le, psi_eq_sum_Icc, psi_eq_sum_Icc,
    ← sum_union (disjoint_left.2 fun n hn hn' ↦ (hgt n hn).not_ge (mem_Icc.1 hn').2)]
  refine sum_le_sum_of_subset_of_nonneg (union_subset (fun n hn ↦ ?_)
    (Icc_subset_Icc_right hfloor)) fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  exact mem_Icc.2 ⟨Nat.zero_le _, (mem_Icc.1 (mem_filter.1 hn).1).2⟩

/-- The parameters of a window. For `c₀ > 0`, `T ≥ 1` and `m ≥ T ^ 2`, with `δ = c₀ / T` and
`y = m (e ^ δ - e ^ (-δ)) + 1`: `m / T ≥ 1`, `√m ≤ m / T`,
`c₀ (m / T) + 1 ≤ y ≤ (c₀ (e ^ c₀ + 1) + 1) (m / T)`, and `√(m e ^ δ) ≤ e ^ c₀ (m / T)`. -/
private theorem window_params {c₀ T m : ℝ} (hc₀ : 0 < c₀) (hT : 1 ≤ T) (hm : T ^ 2 ≤ m) :
    1 ≤ m / T ∧ √m ≤ m / T ∧
      c₀ * (m / T) + 1 ≤ m * (exp (c₀ / T) - exp (-(c₀ / T))) + 1 ∧
      m * (exp (c₀ / T) - exp (-(c₀ / T))) + 1 ≤ (c₀ * (exp c₀ + 1) + 1) * (m / T) ∧
      √(m * exp (c₀ / T)) ≤ exp c₀ * (m / T) := by
  have hT0 : 0 < T := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hR1 : 1 ≤ m / T := (one_le_div hT0).2 (by nlinarith)
  have hRm : √m ≤ m / T := sqrt_le_iff.2 ⟨by positivity, by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith⟩
  set δ := c₀ / T with hδ
  have hδ0 : 0 < δ := div_pos hc₀ hT0
  have hδc : δ ≤ c₀ := div_le_self hc₀.le hT
  have hmδ : m * δ = c₀ * (m / T) := by
    rw [hδ]
    ring
  have h1 : δ + 1 ≤ exp δ := add_one_le_exp δ
  have h2 : exp (-δ) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h3 := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg δ) (exp_pos δ).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h3
  have h4 := mul_le_mul_of_nonneg_left (exp_le_exp.2 hδc) hδ0.le
  have hlow := mul_le_mul_of_nonneg_left (by linarith : δ ≤ exp δ - exp (-δ)) hm0.le
  have hup := mul_le_mul_of_nonneg_left
    (by linarith [one_sub_le_exp_neg δ] : exp δ - exp (-δ) ≤ δ * (exp c₀ + 1)) hm0.le
  refine ⟨hR1, hRm, by linarith, by nlinarith, ?_⟩
  rw [sqrt_mul hm0.le]
  have hsq : √(exp δ) ≤ exp c₀ :=
    (sqrt_le_iff.2 ⟨(exp_pos δ).le, by nlinarith [exp_pos δ]⟩).trans (exp_le_exp.2 hδc)
  calc √m * √(exp δ) ≤ m / T * exp c₀ := mul_le_mul hRm hsq (sqrt_nonneg _) (by positivity)
    _ = exp c₀ * (m / T) := mul_comm _ _

/-- For a window above the threshold `m ≥ (e² / c₀) ^ 4`, the length `y` of the interval is at
least `e²` and `log (m e ^ (c₀ / T)) ≤ (4 + c₀) log y`: indeed `y ≥ c₀ √m ≥ e² m ^ (1 / 4)`. -/
private theorem window_log_le {c₀ T m : ℝ} (hc₀ : 0 < c₀) (hT : 1 ≤ T) (hm : T ^ 2 ≤ m)
    (hlarge : (exp 2 / c₀) ^ 4 ≤ m) :
    exp 2 ≤ m * (exp (c₀ / T) - exp (-(c₀ / T))) + 1 ∧
      log (m * exp (c₀ / T)) ≤
        (4 + c₀) * log (m * (exp (c₀ / T) - exp (-(c₀ / T))) + 1) := by
  obtain ⟨-, hRm, hylow, -, -⟩ := window_params hc₀ hT hm
  have hm1 : 1 ≤ m := (one_le_pow₀ hT).trans hm
  have hm0 : 0 < m := by linarith
  set y := m * (exp (c₀ / T) - exp (-(c₀ / T))) + 1
  set w := √(√m)
  have hw2 : w ^ 2 = √m := sq_sqrt (sqrt_nonneg m)
  have hw4 : w ^ 4 = m := by
    have h : w ^ 4 = (w ^ 2) ^ 2 := by ring
    rw [h, hw2, sq_sqrt hm0.le]
  have hw1 : 1 ≤ w := one_le_sqrt.2 (one_le_sqrt.2 hm1)
  have hwc : exp 2 ≤ c₀ * w := (div_le_iff₀' hc₀).1 <|
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1
      (hlarge.trans_eq hw4.symm)
  have hyw : exp 2 * w ≤ y := by
    nlinarith [mul_le_mul_of_nonneg_right hwc (by positivity : 0 ≤ w),
      mul_le_mul_of_nonneg_left hRm hc₀.le]
  have hy2 : exp 2 ≤ y := (le_mul_of_one_le_right (exp_pos 2).le hw1).trans hyw
  have hy0 : 0 < y := (exp_pos 2).trans_le hy2
  have hLy : 2 ≤ log y := (le_log_iff_exp_le hy0).2 hy2
  have hlogw : 2 + log w ≤ log y := by
    have h := log_le_log (by positivity) hyw
    rwa [log_mul (exp_pos 2).ne' (by positivity), log_exp] at h
  have hlogm : log m = 4 * log w := by
    rw [← hw4, log_pow]
    norm_num
  refine ⟨hy2, ?_⟩
  rw [log_mul hm0.ne' (exp_pos _).ne', log_exp]
  nlinarith [div_le_self hc₀.le hT, log_nonneg hw1]

/-- The mass of a window of radius `c₀ > 0` above the threshold `m ≥ (e² / c₀) ^ 4`: the interval
has length `y ≥ e²` with `log (m e ^ (c₀ / T)) ≤ (4 + c₀) log y`, so the Brun–Titchmarsh bound
`O(y / log y)` for its primes gives a mass `O(y) = O(m / T)`. -/
private theorem exists_psi_sub_psi_window_le {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T m : ℝ, 1 ≤ T → T ^ 2 ≤ m → (exp 2 / c₀) ^ 4 ≤ m →
      ψ (m * exp (c₀ / T)) - ψ (m * exp (-(c₀ / T)) - 1) ≤ K * (m / T) := by
  obtain ⟨C₀, hC₀, hBT⟩ := exists_primeCounting_floor_add_sub_le_mul_div_log
  obtain ⟨C₁, hC₁, hψ⟩ := exists_psi_add_sub_psi_le
  refine ⟨(4 + c₀) * C₀ * (c₀ * (exp c₀ + 1) + 1) + C₁ * exp c₀, by positivity,
    fun T m hT hm hlarge ↦ ?_⟩
  obtain ⟨-, -, -, hyup, hsq⟩ := window_params hc₀ hT hm
  obtain ⟨hy2, hlogX⟩ := window_log_le hc₀ hT hm hlarge
  set y := m * (exp (c₀ / T) - exp (-(c₀ / T))) + 1 with hy
  have hX : m * exp (-(c₀ / T)) - 1 + y = m * exp (c₀ / T) := by
    rw [hy]
    ring
  have hy1 : 1 < y := (one_lt_exp_iff.2 two_pos).trans_le hy2
  have hLy : 0 < log y := log_pos hy1
  have hP := hBT (m * exp (-(c₀ / T)) - 1) y hy1
  have hψ' := hψ (m * exp (-(c₀ / T)) - 1) y (by linarith)
  rw [hX] at hP hψ'
  have hP0 : 0 ≤ (Nat.primeCounting ⌊m * exp (c₀ / T)⌋₊ : ℝ) -
      Nat.primeCounting ⌊m * exp (-(c₀ / T)) - 1⌋₊ :=
    sub_nonneg.2 (Nat.cast_le.2 (Nat.monotone_primeCounting (Nat.floor_mono (by linarith))))
  calc ψ (m * exp (c₀ / T)) - ψ (m * exp (-(c₀ / T)) - 1)
      ≤ (4 + c₀) * log y * (C₀ * y / log y) + C₁ * (exp c₀ * (m / T)) :=
        hψ'.trans (add_le_add (mul_le_mul hlogX hP hP0 (by positivity))
          (mul_le_mul_of_nonneg_left hsq hC₁))
    _ = (4 + c₀) * C₀ * y + C₁ * exp c₀ * (m / T) := by
        field_simp
    _ ≤ (4 + c₀) * C₀ * ((c₀ * (exp c₀ + 1) + 1) * (m / T)) + C₁ * exp c₀ * (m / T) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hyup (by positivity)) _
    _ = ((4 + c₀) * C₀ * (c₀ * (exp c₀ + 1) + 1) + C₁ * exp c₀) * (m / T) := by ring

/-- The bound for the von Mangoldt weight of a window of positive radius `c₀`. -/
private theorem exists_sum_vonMangoldt_window_le_of_pos {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ T m : ℝ, 1 ≤ T → T ^ 2 ≤ m →
      ∑ n ∈ (Icc 1 ⌊m * exp (c₀ / T)⌋₊).filter (fun n : ℕ ↦ |log (n / m)| ≤ c₀ / T), Λ n ≤
        C * m / T := by
  obtain ⟨K, hK, hlargeK⟩ := exists_psi_sub_psi_window_le hc₀
  refine ⟨K + 7 * (exp c₀ * (exp 2 / c₀) ^ 4), by positivity, fun T m hT hm ↦ ?_⟩
  have hT0 : 0 < T := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  obtain ⟨hR1, -, -, -, -⟩ := window_params hc₀ hT hm
  have hR0 : 0 ≤ m / T := by positivity
  have hM : 0 ≤ 7 * (exp c₀ * (exp 2 / c₀) ^ 4) := by positivity
  rw [mul_div_assoc]
  refine (sum_window_le_psi_sub_psi m (div_nonneg hc₀.le hT0.le)).trans ?_
  rcases le_or_gt ((exp 2 / c₀) ^ 4) m with hlarge | hsmall
  · exact (hlargeK T m hT hm hlarge).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) hR0)
  · have hψX := psi_le_const_mul_self (x := m * exp (c₀ / T)) (by positivity)
    have hlog4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (zero_lt_four' ℝ)]
    have hexp : exp (c₀ / T) ≤ exp c₀ := exp_le_exp.2 (div_le_self hc₀.le hT)
    have hX : m * exp (c₀ / T) ≤ exp c₀ * (exp 2 / c₀) ^ 4 := by
      rw [mul_comm]
      exact mul_le_mul hexp hsmall.le hm0.le (exp_pos c₀).le
    calc ψ (m * exp (c₀ / T)) - ψ (m * exp (-(c₀ / T)) - 1)
        ≤ ψ (m * exp (c₀ / T)) := sub_le_self _ (psi_nonneg _)
      _ ≤ 7 * (exp c₀ * (exp 2 / c₀) ^ 4) :=
          hψX.trans ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hX (by norm_num)))
      _ ≤ 7 * (exp c₀ * (exp 2 / c₀) ^ 4) * (m / T) := le_mul_of_one_le_right hM hR1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) hR0

/-- **The von Mangoldt weight of a multiplicative window.** For each real `c₀` there is a constant
`C > 0` such that for all real `T ≥ 1` and `m ≥ T ^ 2`,
`∑_{n ≥ 1, |log (n / m)| ≤ c₀ / T} Λ(n) ≤ C m / T`. The sum is over all prime powers `n` in the
window `m e ^ (-c₀ / T) ≤ n ≤ m e ^ (c₀ / T)`. The statement has content for `c₀ > 0`; a window of
radius `c₀ ≤ 0` is contained in the window of radius `1`. -/
theorem exists_sum_vonMangoldt_window_le (c₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T m : ℝ, 1 ≤ T → T ^ 2 ≤ m →
      ∑ n ∈ (Icc 1 ⌊m * exp (c₀ / T)⌋₊).filter (fun n : ℕ ↦ |log (n / m)| ≤ c₀ / T), Λ n ≤
        C * m / T := by
  rcases lt_or_ge 0 c₀ with hc₀ | hc₀
  · exact exists_sum_vonMangoldt_window_le_of_pos hc₀
  obtain ⟨C, hC, h⟩ := exists_sum_vonMangoldt_window_le_of_pos one_pos
  refine ⟨C, hC, fun T m hT hm ↦ (sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_)
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg).trans (h T m hT hm)⟩
  have hT0 : 0 < T := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hle : c₀ / T ≤ 1 / T := div_le_div_of_nonneg_right (hc₀.trans zero_le_one) hT0.le
  obtain ⟨hn, hlog⟩ := mem_filter.1 hn
  exact mem_filter.2 ⟨Icc_subset_Icc_right (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 hle) hm0.le)) hn, hlog.trans hle⟩

/-! ### Examples -/

/-- The condition `m ≥ T ^ 2` cannot be dropped: for `m = 2` and every `T > 0` the window
contains `n = 2`, of weight `log 2`, while `m / T` tends to `0` as `T` grows. -/
example {c₀ T : ℝ} (hc₀ : 0 ≤ c₀) (hT : 0 < T) :
    log 2 ≤ ∑ n ∈ (Icc 1 ⌊2 * exp (c₀ / T)⌋₊).filter (fun n : ℕ ↦ |log (n / 2)| ≤ c₀ / T),
      Λ n := by
  have hδ : 0 ≤ c₀ / T := div_nonneg hc₀ hT.le
  have hmem : 2 ∈ (Icc 1 ⌊2 * exp (c₀ / T)⌋₊).filter fun n : ℕ ↦ |log (n / 2)| ≤ c₀ / T := by
    refine mem_filter.2 ⟨mem_Icc.2 ⟨one_le_two, Nat.le_floor ?_⟩, by simpa using hδ⟩
    rw [Nat.cast_ofNat]
    linarith [one_le_exp hδ]
  have h := single_le_sum (f := fun n : ℕ ↦ Λ n)
    (fun n _ ↦ ArithmeticFunction.vonMangoldt_nonneg) hmem
  rwa [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat] at h

end TauCeti
