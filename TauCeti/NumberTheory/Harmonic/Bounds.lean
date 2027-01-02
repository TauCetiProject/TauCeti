/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.Defs
import TauCeti.Analysis.SpecialFunctions.Log.OneAddInv
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.SpecialFunctions.Log.OneAddInv

/-!
# Bounds on harmonic-type sums

From Mathlib's harmonic-number bound `harmonic n ≤ 1 + log n` (`harmonic_le_one_add_log`), the
tail sum `∑ k ∈ Ioc 1 n, (k : ℝ)⁻¹` is at most `log n`, so bounding `log k ≤ log n` yields
`∑_{k=1}^n (log k) / k ≤ (log n)²` for every natural number `n`.

Near the line `σ = 1`, for any `c ≥ 0` and `σ ≥ 1 - c / log n`, each term satisfies
`k^{-σ} ≤ k^{-1} * n^{c / log n} = exp c / k`, giving
`∑_{k=1}^n (log k) k^{-σ} ≤ exp c * (log n)²` for every `n : ℕ` (the cases `n = 0, 1` reduce to
`0 ≤ 0`). These bounds control the finite initial Dirichlet polynomial of `L'(σ, χ)` after
partial summation up to the level `N`.

Differences of harmonic numbers are logarithms up to the end terms: for `a ≤ b`,
`log ((b + 1) / (a + 1)) ≤ H_b - H_a`, because Mathlib's sequence `H_n - log (n + 1)`, which
converges to the Euler–Mascheroni constant, is increasing. The midpoint rule, which compares
`1 / k` with `log ((2k + 1) / (2k - 1))`, gives an upper bound and a lower bound with a smaller
error: `H_b - H_a` is at most `log ((2b + 1) / (2a + 1))`, and falls short of it by at most
`(1/(2a + 1)² - 1/(2b + 1)²) / 6`.

The same Mathlib bound controls any sum of reciprocals `∑_{i ∈ s} (d i)⁻¹` whose positive
denominators are distinct elements of `[1, m]`: those reciprocals form a subfamily of the harmonic
sum `∑_{j=1}^m 1/j`.

In the other direction, `log (1 + t) ≤ t` telescopes along an arithmetic progression: for
`a > 0` and `d ≥ 0`, `log (a + n d) - log a ≤ d ∑_{i < n} 1/(a + i d)`. For `a = 1`, `d = 2` this
is `log (2 n + 1) ≤ 2 ∑_{i < n} 1/(2 i + 1)`, the odd-denominator analogue of Mathlib's
`log_add_one_le_harmonic`. Conversely, comparing `1/(2 i + 1)` with `1/(2 i)` gives
`∑_{i < n} 1/(2 i + 1) ≤ (3 + log n) / 2`.

## Main results

* `Nat.sum_Icc_log_div_le_log_sq`: `∑ k ∈ Finset.Icc 1 n, Real.log k / k ≤ (Real.log n) ^ 2`
  for all `n : ℕ`.
* `Nat.sum_Icc_log_mul_rpow_neg_le_exp_mul_log_sq`:
  `∑ k ∈ Finset.Icc 1 n, Real.log k * k ^ (-σ) ≤ Real.exp c * (Real.log n) ^ 2` for all `n : ℕ`,
  `0 ≤ c`, and `1 - c / Real.log n ≤ σ`.
* `Finset.sum_inv_le_one_add_log_of_injOn`: if `d i ≤ m` on a finite set `s` and `d` is
  injective on the points of `s` where it is positive, then `∑_{i ∈ s} (d i)⁻¹ ≤ 1 + log m`.
* `Finset.sum_inv_tsub_add_tsub_le_two_mul_harmonic`: reciprocal distances from an interval
  contribute at most one harmonic sum on each side.
* `TauCeti.log_add_one_div_add_one_le_harmonic_sub_harmonic`:
  `log ((b + 1) / (a + 1)) ≤ H_b - H_a` for `a ≤ b`.
* `TauCeti.harmonic_sub_harmonic_le_log_two_mul_add_one_div` and
  `TauCeti.log_two_mul_add_one_div_sub_le_harmonic_sub_harmonic`: the two midpoint bounds on
  `H_b - H_a`.
* `TauCeti.harmonic_sub_harmonic_mem_Icc`: a numerical enclosure of `H_b - H_a` from bounds on
  `(2b + 1) / (2a + 1) * exp (-t)`.
* `TauCeti.log_add_mul_sub_log_le_mul_sum_range_inv`: for `a > 0` and `d ≥ 0`,
  `log (a + n d) - log a ≤ d ∑_{i < n} 1/(a + i d)`.
* `TauCeti.sum_range_inv_two_mul_add_one_le`: `∑_{i < n} 1/(2 i + 1) ≤ (3 + log n) / 2`.
* `TauCeti.cast_tsub_add_tsub_le_abs_sub_of_mem_Icc`: the natural distance to an interval is a
  lower bound on the distance to any real point of that interval.
-/

public section

open Finset

namespace Nat

/-- For every natural number `n`, `∑_{k=1}^n (log k) / k ≤ (log n)²`. -/
theorem sum_Icc_log_div_le_log_sq (n : ℕ) :
    ∑ k ∈ Icc 1 n, Real.log k / (k : ℝ) ≤ Real.log n ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (1 : ℝ) ≤ n := mod_cast hn
  have hsplit : ∑ k ∈ Icc 1 n, Real.log k / (k : ℝ) =
      ∑ k ∈ Ioc 1 n, Real.log k * (k : ℝ)⁻¹ := by
    rw [← sum_erase_add (Icc 1 n) _ (left_mem_Icc.mpr hn), Nat.cast_one, Real.log_one,
      zero_div, add_zero, Icc_erase_left]
    refine sum_congr rfl fun k _ ↦ div_eq_mul_inv _ _
  have hharm : ∑ k ∈ Ioc 1 n, (k : ℝ)⁻¹ ≤ Real.log n := by
    have hh := harmonic_le_one_add_log n
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
    rw [← sum_erase_add (Icc 1 n) _ (left_mem_Icc.mpr hn), Nat.cast_one, inv_one,
      Icc_erase_left] at hh
    linarith
  rw [hsplit]
  calc
    ∑ k ∈ Ioc 1 n, Real.log k * (k : ℝ)⁻¹
      ≤ ∑ k ∈ Ioc 1 n, Real.log n * (k : ℝ)⁻¹ := by
        refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hk' := mem_Ioc.mp hk
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
          (by exact_mod_cast hk'.2)
    _ = Real.log n * ∑ k ∈ Ioc 1 n, (k : ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ Real.log n * Real.log n := mul_le_mul_of_nonneg_left hharm (Real.log_nonneg hn')
    _ = Real.log n ^ 2 := (sq _).symm

/-- For every `n : ℕ`, `0 ≤ c`, and `σ ≥ 1 - c / log n`,
`∑_{k=1}^n (log k) k^{-σ} ≤ exp c * (log n)²`. -/
theorem sum_Icc_log_mul_rpow_neg_le_exp_mul_log_sq (n : ℕ) {c σ : ℝ} (hc : 0 ≤ c)
    (hσ : 1 - c / Real.log n ≤ σ) :
    ∑ k ∈ Icc 1 n, Real.log k * (k : ℝ) ^ (-σ) ≤ Real.exp c * Real.log n ^ 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hn_pow : (n : ℝ) ^ (c / Real.log n) = Real.exp c := by
    rw [Real.rpow_def_of_pos hn0, mul_div_cancel₀ _ hlog_pos.ne']
  calc
    ∑ k ∈ Icc 1 n, Real.log k * (k : ℝ) ^ (-σ)
      ≤ ∑ k ∈ Icc 1 n, Real.exp c * (Real.log k / k) := by
        refine sum_le_sum fun k hk ↦ ?_
        have hk1 : (1 : ℝ) ≤ k := mod_cast (mem_Icc.mp hk).1
        have hkn : (k : ℝ) ≤ n := mod_cast (mem_Icc.mp hk).2
        have hk0 : (0 : ℝ) < k := zero_lt_one.trans_le hk1
        have hrpow : (k : ℝ) ^ (-σ) ≤ Real.exp c / k := by
          calc
            (k : ℝ) ^ (-σ) ≤ (k : ℝ) ^ (-1 + c / Real.log n) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
            _ = (k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ (c / Real.log n) := Real.rpow_add hk0 _ _
            _ ≤ (k : ℝ)⁻¹ * (n : ℝ) ^ (c / Real.log n) := by
              rw [Real.rpow_neg_one]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hk0.le hkn (div_nonneg hc hlog_pos.le)) (by positivity)
            _ = Real.exp c / k := by rw [hn_pow, div_eq_mul_inv, mul_comm]
        calc
          Real.log k * (k : ℝ) ^ (-σ) ≤ Real.log k * (Real.exp c / k) :=
            mul_le_mul_of_nonneg_left hrpow (Real.log_nonneg hk1)
          _ = Real.exp c * (Real.log k / k) := by ring
    _ = Real.exp c * ∑ k ∈ Icc 1 n, Real.log k / (k : ℝ) := (mul_sum _ _ _).symm
    _ ≤ Real.exp c * Real.log n ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_Icc_log_div_le_log_sq n) (Real.exp_nonneg c)

end Nat

namespace TauCeti

/-- For `a ≤ b`, the harmonic difference `H_b - H_a = 1/(a + 1) + ⋯ + 1/b` is at least
`log ((b + 1) / (a + 1))`. -/
theorem log_add_one_div_add_one_le_harmonic_sub_harmonic {a b : ℕ} (hab : a ≤ b) :
    Real.log ((b + 1) / (a + 1)) ≤ (harmonic b : ℝ) - harmonic a := by
  have h := Real.strictMono_eulerMascheroniSeq.monotone hab
  rw [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq] at h
  rw [Real.log_div (by positivity) (by positivity)]
  linarith

/-- The midpoint upper bound on a harmonic difference: for `a ≤ b`,
`H_b - H_a = 1/(a + 1) + ⋯ + 1/b` is at most `log ((2b + 1) / (2a + 1))`. -/
theorem harmonic_sub_harmonic_le_log_two_mul_add_one_div {a b : ℕ} (hab : a ≤ b) :
    (harmonic b : ℝ) - harmonic a ≤ Real.log ((2 * b + 1) / (2 * a + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp [div_self (by positivity : (2 * (a : ℝ) + 1) ≠ 0)]
  | succ b _ ih =>
    have h := Real.two_mul_sub_one_div_add_one_le_log
      (x := (2 * ((b + 1 : ℕ) : ℝ) + 1) / (2 * b + 1))
      (by rw [one_le_div (by positivity)]; push_cast; linarith)
    have he : 2 * ((2 * ((b + 1 : ℕ) : ℝ) + 1) / (2 * b + 1) - 1) /
        ((2 * ((b + 1 : ℕ) : ℝ) + 1) / (2 * b + 1) + 1) = ((b : ℝ) + 1)⁻¹ := by
      push_cast
      field_simp
      ring
    rw [he, Real.log_div (by positivity) (by positivity)] at h
    rw [Real.log_div (by positivity) (by positivity)] at ih ⊢
    rw [harmonic_succ]
    push_cast at h ⊢
    linarith

/-- The midpoint lower bound on a harmonic difference: for `a ≤ b`,
`H_b - H_a = 1/(a + 1) + ⋯ + 1/b` is at least `log ((2b + 1) / (2a + 1))` minus
`(1/(2a + 1)² - 1/(2b + 1)²) / 6`. -/
theorem log_two_mul_add_one_div_sub_le_harmonic_sub_harmonic {a b : ℕ} (hab : a ≤ b) :
    Real.log ((2 * b + 1) / (2 * a + 1)) -
        (1 / (2 * (a : ℝ) + 1) ^ 2 - 1 / (2 * (b : ℝ) + 1) ^ 2) / 6 ≤
      (harmonic b : ℝ) - harmonic a := by
  induction b, hab using Nat.le_induction with
  | base => simp [div_self (by positivity : (2 * (a : ℝ) + 1) ≠ 0)]
  | succ b _ ih =>
    -- With `x = b + 1/2`, the step is the midpoint upper bound for `log (1 + 1 / x)`.
    have h := Real.log_one_add_inv_le_two_div_add (a := (b : ℝ) + 1 / 2) (by positivity)
    have hx : 1 + ((b : ℝ) + 1 / 2)⁻¹ = (2 * ((b + 1 : ℕ) : ℝ) + 1) / (2 * b + 1) := by
      push_cast
      field_simp
      ring
    have hstep : 1 / (6 * ((b : ℝ) + 1 / 2) * (b + 1 / 2 + 1) * (2 * (b + 1 / 2) + 1)) ≤
        (1 / (2 * (b : ℝ) + 1) ^ 2 - 1 / (2 * ((b + 1 : ℕ) : ℝ) + 1) ^ 2) / 6 := by
      have hd : (1 / (2 * (b : ℝ) + 1) ^ 2 - 1 / (2 * ((b + 1 : ℕ) : ℝ) + 1) ^ 2) / 6 -
          1 / (6 * ((b : ℝ) + 1 / 2) * (b + 1 / 2 + 1) * (2 * (b + 1 / 2) + 1)) =
          1 / (3 * (b + 1) * (2 * b + 1) ^ 2 * (2 * b + 3) ^ 2) := by
        push_cast
        field_simp
        ring
      rw [← sub_nonneg, hd]
      positivity
    have he : 2 / (2 * ((b : ℝ) + 1 / 2) + 1) = ((b : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    rw [hx, he, Real.log_div (by positivity) (by positivity)] at h
    rw [Real.log_div (by positivity) (by positivity)] at ih ⊢
    rw [harmonic_succ]
    push_cast at h hstep ⊢
    linarith

/-- A numerical enclosure of a harmonic difference close to `t`. Let `a ≤ b`. If
`x = (2b + 1) / (2a + 1) / e^t` lies in `[l, u]` with `l ≥ 1`, then `H_b - H_a` lies between
`t + 2 (l - 1) / (l + 1) - 1 / (6 (2a + 1)²)` and `t + (u - 1)`. This combines the midpoint bounds
with `2 (x - 1) / (x + 1) ≤ log x ≤ x - 1`. -/
theorem harmonic_sub_harmonic_mem_Icc {a b : ℕ} {t l u : ℝ} (hab : a ≤ b) (hl : 1 ≤ l)
    (hlx : l ≤ (2 * b + 1) / (2 * a + 1) * Real.exp (-t))
    (hxu : (2 * b + 1) / (2 * a + 1) * Real.exp (-t) ≤ u) :
    (harmonic b : ℝ) - harmonic a ∈
      Set.Icc (t + 2 * (l - 1) / (l + 1) - 1 / (6 * (2 * (a : ℝ) + 1) ^ 2)) (t + (u - 1)) := by
  have hlog : Real.log ((2 * b + 1) / (2 * a + 1)) =
      t + Real.log ((2 * b + 1) / (2 * a + 1) * Real.exp (-t)) := by
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
    ring
  constructor
  · have h := log_two_mul_add_one_div_sub_le_harmonic_sub_harmonic hab
    have hl' := (Real.two_mul_sub_one_div_add_one_le_log hl).trans
      (Real.log_le_log (by linarith) hlx)
    have hB : 0 ≤ 1 / (2 * (b : ℝ) + 1) ^ 2 := by positivity
    have hu : 1 / (6 * (2 * (a : ℝ) + 1) ^ 2) = 1 / (2 * (a : ℝ) + 1) ^ 2 / 6 := by field_simp
    rw [hu]
    linarith
  · have h := harmonic_sub_harmonic_le_log_two_mul_add_one_div hab
    have hu' := Real.log_le_sub_one_of_pos
      (x := (2 * b + 1) / (2 * a + 1) * Real.exp (-t)) (by positivity)
    linarith

/-- The reciprocals of an arithmetic progression `a, a + d, …, a + (n - 1) d` with `a > 0` and
`d ≥ 0` bound a logarithm from above (equivalently, their sum is at least a logarithm):
`log (a + n d) - log a ≤ d ∑_{i < n} 1/(a + i d)`. -/
theorem log_add_mul_sub_log_le_mul_sum_range_inv {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (n : ℕ) :
    Real.log (a + n * d) - Real.log a ≤ d * ∑ i ∈ range n, (a + i * d)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Each step is `log (1 + t) ≤ t` with `t = d / (a + n d)`.
    have hpos : 0 < a + n * d := by positivity
    have hstep : Real.log (a + (n + 1 : ℕ) * d) - Real.log (a + n * d) ≤ d * (a + n * d)⁻¹ := by
      rw [← Real.log_div (by positivity) hpos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      push_cast
      field_simp
      ring
    rw [sum_range_succ, mul_add]
    linarith

/-- The sum of the reciprocals of the first `n` odd numbers is at most `(3 + log n) / 2`.
This is the upper companion of `TauCeti.log_add_mul_sub_log_le_mul_sum_range_inv` for `a = 1`,
`d = 2`. -/
theorem sum_range_inv_two_mul_add_one_le (n : ℕ) :
    ∑ i ∈ range n, ((2 * i + 1 : ℝ))⁻¹ ≤ (3 + Real.log n) / 2 := by
  rcases n with _ | m
  · norm_num
  -- The first term is `1`; each later term `1/(2 i + 1)` is below `1/(2 i)`, so the remaining
  -- terms are at most half the harmonic sum `H_m`, and `H_m ≤ 1 + log m`.
  have hterm : ∑ i ∈ range m, ((2 * (i + 1 : ℕ) + 1 : ℝ))⁻¹ ≤ (harmonic m : ℝ) / 2 := by
    rw [harmonic, Rat.cast_sum, sum_div]
    refine sum_le_sum fun i _ ↦ ?_
    push_cast
    rw [div_eq_mul_inv, ← mul_inv]
    gcongr
    linarith
  have hlog : Real.log m ≤ Real.log (m + 1 : ℕ) := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · exact Real.log_le_log (by positivity) (by push_cast; linarith)
  rw [sum_range_succ']
  push_cast at hterm hlog ⊢
  linarith [harmonic_le_one_add_log m]

open Real in
/-- For positive `k`, twice the sum of the first `k` odd reciprocals plus the next odd
reciprocal is at least `7 / 3 + log ((2k + 1) / 3)`. Equality holds at `k = 1`. -/
theorem seven_div_three_add_log_div_three_le_sub_add_odd_harmonic_sum {k : ℕ} (hk : 0 < k) :
    7 / 3 + log ((2 * (k : ℝ) + 1) / 3) ≤
      1 - 2 * k / (2 * (k : ℝ) + 1) + ∑ j ∈ range k, 2 / (2 * (j : ℝ) + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    let r := 2 * (k : ℝ) + 1
    have hr : 0 < r := by unfold r; positivity
    have hl : log ((r + 2) / 3) - log (r / 3) ≤ 1 / r + 1 / (r + 2) := by
      rw [← log_div (by positivity) (by positivity),
        show (r + 2) / 3 / (r / 3) = 1 + (r / 2)⁻¹ by field_simp]
      refine (log_one_add_inv_le (by positivity)).trans_eq ?_
      field_simp
      ring
    rw [sum_range_succ, Nat.cast_succ, show 2 * ((k : ℝ) + 1) + 1 = r + 2 by unfold r; ring]
    have hdiff : 2 * ((k : ℝ) + 1) / (r + 2) - 2 * k / r = 1 / r - 1 / (r + 2) := by
      field_simp
      unfold r
      ring
    unfold r at *
    linear_combination ih + hl + hdiff

open Real in
/-- For `4k + 2 ≤ N ≤ 4k + 6` and positive `k`, twice the sum of the first `k + 1` odd
reciprocals plus `1 - 4(k + 1) / N` is at least `7 / 3 + log (N / 6)`. -/
theorem seven_div_three_add_log_div_six_le_sub_add_odd_harmonic_sum {k : ℕ} (hk : 0 < k)
    {N : ℝ} (hlo : 4 * (k : ℝ) + 2 ≤ N) (hhi : N ≤ 4 * (k : ℝ) + 6) :
    7 / 3 + log (N / 6) ≤ 1 - 4 * ((k : ℝ) + 1) / N +
      ∑ j ∈ range (k + 1), 2 / (2 * (j : ℝ) + 1) := by
  have hn : 0 < N := by linarith [(k.cast_nonneg (α := ℝ))]
  have hc : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ 2 * (k + 1) / 3 * t - log t) :=
    ((convexOn_id (convex_Ioi (0 : ℝ))).smul (by positivity : 0 ≤ 2 * ((k : ℝ) + 1) / 3)).sub
      strictConcaveOn_log_Ioi.concaveOn
  have ht : (N / 6)⁻¹ ∈ Set.Icc ((2 * ((k : ℝ) + 1) + 1) / 3)⁻¹
      ((2 * (k : ℝ) + 1) / 3)⁻¹ :=
    ⟨by gcongr ?_⁻¹; linarith,
      by gcongr ?_⁻¹; linarith⟩
  have hm := hc.le_max_of_mem_Icc (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) ht
  simp only [log_inv, sub_neg_eq_add] at hm
  rw [show 4 * ((k : ℝ) + 1) / N = 2 * (k + 1) / 3 * (N / 6)⁻¹ by ring]
  have h₁ := seven_div_three_add_log_div_three_le_sub_add_odd_harmonic_sum (Nat.succ_pos k)
  have h₂ := seven_div_three_add_log_div_three_le_sub_add_odd_harmonic_sum hk
  rw [Nat.cast_succ, sum_range_succ] at h₁
  rw [sum_range_succ]
  rcases le_max_iff.mp hm with hm | hm
  · rw [show 2 * ((k : ℝ) + 1) / 3 * ((2 * ((k : ℝ) + 1) + 1) / 3)⁻¹ =
        2 * (k + 1) / (2 * (k + 1) + 1) by rw [inv_div]; ring] at hm
    linarith
  · rw [show 2 * ((k : ℝ) + 1) / 3 * ((2 * (k : ℝ) + 1) / 3)⁻¹ =
        2 * k / (2 * k + 1) + 2 / (2 * k + 1) by rw [inv_div]; ring] at hm
    linarith

/-- The natural distance from `n` to `[a, b]` is no larger than its real distance to any point
`x ∈ [a, b]`. -/
theorem cast_tsub_add_tsub_le_abs_sub_of_mem_Icc {a b n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) b) :
    ((a - n : ℕ) + (n - b : ℕ) : ℝ) ≤ |x - n| := by
  have hab : a ≤ b := Nat.cast_le.mp (hx.1.trans hx.2)
  rcases le_or_gt n a with h | h
  · rw [Nat.sub_eq_zero_of_le (h.trans hab), Nat.cast_zero, add_zero, Nat.cast_sub h]
    exact (sub_le_sub_right hx.1 _).trans (le_abs_self _)
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, zero_add]
    rcases le_or_gt b n with hbn | hbn
    · rw [Nat.cast_sub hbn, abs_sub_comm]
      exact (sub_le_sub_left hx.2 _).trans (le_abs_self _)
    · rw [Nat.sub_eq_zero_of_le hbn.le, Nat.cast_zero]
      exact abs_nonneg _

end TauCeti

namespace Finset

/-- A map `d` into `[0, m]` that is injective where it is positive has `∑ (d i)⁻¹ ≤ 1 + log m`
over any finite set `s`: its positive values are distinct elements of `[1, m]`. -/
theorem sum_inv_le_one_add_log_of_injOn {ι : Type*} (s : Finset ι) (m : ℕ) (d : ι → ℕ)
    (hd : ∀ i ∈ s, d i ≤ m) (hi : Set.InjOn d ↑(s.filter (fun i ↦ 0 < d i))) :
    (∑ i ∈ s, (d i : ℝ)⁻¹) ≤ 1 + Real.log m := by
  rw [← sum_filter_add_sum_filter_not _ (fun i ↦ 0 < d i)]
  have hz : (∑ i ∈ s.filter (fun i ↦ ¬0 < d i), (d i : ℝ)⁻¹) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [Nat.eq_zero_of_not_pos (mem_filter.mp hi).2]
  rw [hz, add_zero, ← sum_image (f := fun j : ℕ ↦ (j : ℝ)⁻¹) hi]
  refine (sum_le_sum_of_subset_of_nonneg (t := Icc 1 m) ?_ (fun n _ _ ↦ by positivity)).trans ?_
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨(mem_filter.mp hi).2, hd i (mem_filter.mp hi).1⟩
  · simpa only [harmonic_eq_sum_Icc (n := m), Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log m

/-- If all distances from a natural interval `[a, b]` to points of `s` are at most `N`, the
reciprocal distances sum to at most `2 * harmonic N`: each positive distance occurs at most once
on each side. Points in the interval contribute zero. -/
theorem sum_inv_tsub_add_tsub_le_two_mul_harmonic (s : Finset ℕ) {a b N : ℕ} (hab : a ≤ b)
    (hs : ∀ n ∈ s, (a - n) + (n - b) ≤ N) :
    (∑ n ∈ s, ((a - n : ℕ) + (n - b : ℕ) : ℝ)⁻¹) ≤ 2 * (harmonic N : ℝ) := by
  rw [← sum_filter_add_sum_filter_not s (· < a)]
  have hright :
      (∑ n ∈ s.filter (fun n ↦ ¬ n < a), ((a - n : ℕ) + (n - b : ℕ) : ℝ)⁻¹) =
        ∑ n ∈ s.filter (b < ·), ((a - n : ℕ) + (n - b : ℕ) : ℝ)⁻¹ := by
    symm
    apply sum_subset
    · intro n hn
      obtain ⟨hns, hn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hns, by omega⟩
    · intro n hn hnb
      obtain ⟨hns, hn⟩ := mem_filter.mp hn
      have hbn : n ≤ b := by simpa [hns] using hnb
      simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hn), Nat.sub_eq_zero_of_le hbn]
  rw [hright, harmonic_eq_sum_Icc, Rat.cast_sum, two_mul]
  push_cast
  refine add_le_add (sum_le_sum_of_injOn (a - ·) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity))
    (sum_le_sum_of_injOn (· - b) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity))
  · intro i hi j hj heq
    simp only [mem_coe, mem_filter] at hi hj
    dsimp at heq
    omega
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    obtain ⟨hns, hn⟩ := mem_filter.mp hn
    have hd := hs n hns
    exact mem_Icc.mpr (by omega)
  · intro n hn
    have hnb : n ≤ b := (mem_filter.mp hn).2.le.trans hab
    simp [Nat.sub_eq_zero_of_le hnb]
  · intro i hi j hj heq
    simp only [mem_coe, mem_filter] at hi hj
    dsimp at heq
    omega
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    obtain ⟨hns, hn⟩ := mem_filter.mp hn
    have hd := hs n hns
    exact mem_Icc.mpr (by omega)
  · intro n hn
    have han : a ≤ n := hab.trans (mem_filter.mp hn).2.le
    simp [Nat.sub_eq_zero_of_le han]

end Finset
