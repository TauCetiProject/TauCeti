/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Log.UnitCircle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.AbsSinSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.Basic

/-!
# Finite bounds for the logarithmic trigonometric series

The series `∑ cos (j x) / j` and `∑ sin (j x) / j` are the real and imaginary parts of
`-log (1 - exp (x i))`. This file proves three finite estimates for their truncations, due to
Pomerance, which enter the Fourier-analytic proofs of explicit Pólya–Vinogradov inequalities.

* `Real.neg_log_two_sub_two_div_lt_sum_Icc_cos_mul_div`: for every real `x` and `n`,
  `∑_{j=1}^n cos (j x) / j > -log 2 - 2 / n` (Pomerance's Lemma 2). The constant `-log 2`
  cannot be raised: it is the value of the series at `x = π`.
* `Real.sum_abs_sub_sum_Icc_sin_mul_div_lt`: the tails
  `R_n(x) = (π - x) / 2 - ∑_{j=1}^n sin (j x) / j` of the sawtooth series at the points
  `x = 2π a / q`, `1 ≤ a < q`, have absolute values summing
  to less than `(2q / π) log (4q / π) / (n + 1)` (Pomerance's Lemma 4).
* `Real.sum_Icc_abs_sin_mul_div_lt`: for every real `x` and `n`,
  `∑_{j=1}^n |sin (j x)| / j < (2 / π) log n + (2 / π) (γ + log 2 + 3 / n)` (Pomerance's
  Lemma 3), with `γ` the Euler–Mascheroni constant. It bounds the main term of the Fourier
  expansion of a character interval sum.

## Implementation notes

Pomerance obtains Lemma 2 from Young's location of the minimum of the cosine sum. Here it comes
from the closed form `-log (2 sin (x / 2))` of the series and the truncation bound
`Real.abs_sub_sum_Icc_cos_mul_div_le`. By periodicity and evenness it suffices to take
`0 ≤ x ≤ π`. For `n x ≤ π / 2` every term is nonnegative. Otherwise `t = 1 / sin (x / 2)` lies
in `[1, 2n]` by Jordan's inequality, the sum is at least `-log 2 + log t - t / (n + 1)`, and this
concave function of `t` is smallest at an endpoint of `[1, 2n]`. Lemma 4 sums the pointwise
truncation bound `Real.abs_sub_sum_Icc_sin_mul_div_le` against the cosecant-sum bound
`Real.sum_inv_sin_pi_mul_div_lt`. Lemma 3 follows Pomerance: each `|sin (j x)|` is replaced by
its Fourier series `2 / π - (4 / π) ∑_{m ≥ 1} cos (2 m j x) / (4 m² - 1)`
(`Real.hasSum_cos_two_mul_div_four_mul_sq_sub_one`), Lemma 2 bounds every resulting cosine sum
below, the weights `1 / (4 m² - 1)` sum to `1 / 2`, and `H_n < log n + γ + 1 / n`.

## References

* C. Pomerance, *Remarks on the Pólya–Vinogradov inequality*, Integers 11 (2011), 531–542,
  Lemmas 2, 3 and 4.
-/

public section

open Finset
open scoped Real

namespace Real

/-- The cosine sum `∑_{j=1}^n cos (j x) / j` is nonnegative when `0 ≤ x` and `n x ≤ π / 2`,
since then every term is. -/
theorem sum_Icc_cos_mul_div_nonneg {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n * x ≤ π / 2) :
    0 ≤ ∑ j ∈ Icc 1 n, cos (j * x) / j := by
  refine sum_nonneg fun j hj ↦ div_nonneg (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) j.cast_nonneg
  · linarith [pi_pos, mul_nonneg j.cast_nonneg hx]
  · have hj : (j : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hj).2
    exact (mul_le_mul_of_nonneg_right hj hx).trans hn

/-- For `n ≥ 1`, the concave function `log t - t / (n + 1)` exceeds `-2 / n` on `[1, 2n]`. It
suffices to check the endpoints, where `log (2n) ≥ 2 - e / (2n)` and `e < 4`. -/
private theorem neg_two_div_lt_log_sub_div {n : ℕ} (hn : n ≠ 0) {t : ℝ}
    (ht : t ∈ Set.Icc (1 : ℝ) (2 * n)) : -2 / n < log t - t / (n + 1) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hconc : ConcaveOn ℝ (Set.Ioi 0) fun t ↦ log t - t / (n + 1) := by
    have hlin : ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun t ↦ t / (n + 1) := by
      simpa only [smul_eq_mul, inv_mul_eq_div, id_eq] using
        (convexOn_id (convex_Ioi (0 : ℝ))).smul (c := (n + 1 : ℝ)⁻¹) (by positivity)
    exact strictConcaveOn_log_Ioi.concaveOn.sub hlin
  have hmin := hconc.min_le_of_mem_Icc (Set.mem_Ioi.mpr one_pos)
    (Set.mem_Ioi.mpr (by positivity)) ht
  refine lt_of_lt_of_le (lt_min ?_ ?_) hmin <;> simp only [neg_div]
  · rw [log_one, zero_sub, neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) hn₀]
    linarith
  · -- `log (2n) - 1 = log (2n / e) ≥ 1 - e / (2n)`, and `e < 4`.
    have he : exp 1 < 4 := exp_one_lt_d9.trans (by norm_num)
    have hlog := one_sub_inv_le_log_of_pos (x := 2 * n / exp 1) (by positivity)
    rw [log_div (by positivity) (exp_pos 1).ne', log_exp, inv_div] at hlog
    have hpos : 0 < 2 / (n + 1) + (2 - exp 1 / 2) / n := by
      have : 0 < 2 - exp 1 / 2 := by linarith
      positivity
    have h₁ : 2 * n / (n + 1 : ℝ) = 2 - 2 / (n + 1) := by field_simp; ring
    have h₂ : (2 - exp 1 / 2) / n = 2 / n - exp 1 / (2 * n) := by field_simp
    linarith

/-- For `n ≥ 1` and `π / (2n) ≤ x ≤ π`, the cosine sum `∑_{j=1}^n cos (j x) / j` exceeds
`-log 2 - 2 / n`. -/
private theorem neg_log_two_sub_two_div_lt_sum_Icc_cos_mul_div_of_mem_Icc {n : ℕ} (hn : n ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Icc (π / (2 * n)) π) :
    -log 2 - 2 / n < ∑ j ∈ Icc 1 n, cos (j * x) / j := by
  have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hx₀ : 0 < x := (by positivity : 0 < π / (2 * n)).trans_le hx.1
  -- Jordan's inequality: `sin (x / 2) ≥ x / π ≥ 1 / (2n)`.
  have hs : 1 / (2 * n) ≤ sin (x / 2) := by
    refine le_trans ?_ (mul_le_sin (by positivity) (by linarith [hx.2]))
    have h := hx.1
    rw [div_le_iff₀ (by positivity)] at h
    rw [show 2 / π * (x / 2) = x / π by ring, div_le_div_iff₀ (by positivity) pi_pos]
    linarith
  have hs₀ : 0 < sin (x / 2) := (by positivity : (0 : ℝ) < 1 / (2 * n)).trans_le hs
  -- The closed form of the series and its truncation error.
  have htail := (abs_le.mp (abs_sub_sum_Icc_cos_mul_div_le x
    ⟨hx₀, hx.2.trans_lt (by linarith [pi_pos])⟩ n)).2
  -- Pass to `t = 1 / sin (x / 2) ∈ [1, 2n]`.
  have ht : (sin (x / 2))⁻¹ ∈ Set.Icc (1 : ℝ) (2 * n) := by
    refine ⟨one_le_inv₀ hs₀ |>.mpr (sin_le_one _), ?_⟩
    rw [inv_le_comm₀ hs₀ (by positivity), ← one_div]
    exact hs
  have hmain := neg_two_div_lt_log_sub_div hn ht
  rw [log_inv] at hmain
  have hlog : log (2 * sin (x / 2)) = log 2 + log (sin (x / 2)) :=
    log_mul two_ne_zero hs₀.ne'
  have hdiv : 1 / ((n + 1) * sin (x / 2)) = (sin (x / 2))⁻¹ / (n + 1) := by
    field_simp
  rw [hlog, hdiv] at htail
  calc -log 2 - 2 / n = -log 2 + -2 / n := by ring
    _ < -log 2 + (-log (sin (x / 2)) - (sin (x / 2))⁻¹ / (n + 1)) := by gcongr
    _ ≤ _ := by linarith

/-- **Pomerance's Lemma 2.** For every real `x` and every `n`,
`∑_{j=1}^n cos (j x) / j > -log 2 - 2 / n`. For `n = 0` both the sum and `2 / n` vanish. -/
theorem neg_log_two_sub_two_div_lt_sum_Icc_cos_mul_div (x : ℝ) (n : ℕ) :
    -log 2 - 2 / n < ∑ j ∈ Icc 1 n, cos (j * x) / j := by
  have hper : Function.Periodic (fun x : ℝ ↦ ∑ j ∈ Icc 1 n, cos (j * x) / j) (2 * π) := by
    intro x
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, (cos_periodic.nat_mul j) (j * x)]
  -- By periodicity and evenness, reduce to an angle in `[0, π]`.
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico two_pi_pos x (-π)
  have heven : ∑ j ∈ Icc 1 n, cos (j * y) / j = ∑ j ∈ Icc 1 n, cos (j * |y|) / j := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← cos_abs (j * y), abs_mul, Nat.abs_cast]
  rw [hxy, heven]
  rcases le_or_gt (n * |y|) (π / 2) with hsmall | hlarge
  · have hnonneg := sum_Icc_cos_mul_div_nonneg (abs_nonneg y) hsmall
    have : 0 < log 2 + 2 / n := by positivity
    linarith
  · have hn : n ≠ 0 := by
      rintro rfl
      simp only [Nat.cast_zero, zero_mul] at hlarge
      linarith [pi_pos]
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine neg_log_two_sub_two_div_lt_sum_Icc_cos_mul_div_of_mem_Icc hn
      ⟨?_, abs_le.mpr ⟨hy.1, by linarith [hy.2]⟩⟩
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- **Pomerance's Lemma 4.** For `q ≥ 1` and every `n`, the tails of the sawtooth series
`(π - x) / 2 - ∑_{j=1}^n sin (j x) / j` at the points `x = 2π a / q`, `1 ≤ a < q`, have absolute
values summing to less than `(2q / π) log (4q / π) / (n + 1)`. -/
theorem sum_abs_sub_sum_Icc_sin_mul_div_lt {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ a ∈ Ico 1 q,
        |(π - 2 * π * a / q) / 2 - ∑ j ∈ Icc 1 n, sin (j * (2 * π * a / q)) / j| <
      2 * q / π * log (4 * q / π) / (n + 1) := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  calc _ ≤ ∑ a ∈ Ico 1 q, (sin (π * a / q))⁻¹ / (n + 1) := by
        refine sum_le_sum fun a ha ↦ ?_
        obtain ⟨ha₁, haq⟩ := mem_Ico.mp ha
        have : (0 : ℝ) < a := by exact_mod_cast ha₁
        have haq' : (a : ℝ) < q := by exact_mod_cast haq
        have hθ : 2 * π * a / q ∈ Set.Ioo 0 (2 * π) := by
          refine ⟨by positivity, ?_⟩
          rw [div_lt_iff₀ hq₀]
          nlinarith [pi_pos]
        have h := abs_sub_sum_Icc_sin_mul_div_le _ hθ n
        rw [show 2 * π * a / q / 2 = π * a / q by ring] at h
        exact h.trans_eq (by rw [mul_comm (n + 1 : ℝ), ← div_div, one_div])
    _ = (∑ a ∈ Ico 1 q, (sin (π * a / q))⁻¹) / (n + 1) := by rw [sum_div]
    _ < _ := div_lt_div_of_pos_right (sum_inv_sin_pi_mul_div_lt hq) (by positivity)

/-- The main step of Pomerance's Lemma 3: expanding each `|sin (j x)|` in its Fourier series
`2 / π - (4 / π) ∑_m cos (2 m j x) / (4 m² - 1)` and bounding every cosine sum
`∑_j cos (j · 2 m x) / j` below by Lemma 2 gives
`π ∑_{j=1}^n |sin (j x)| / j ≤ 2 (H_n + log 2 + 2 / n)`, since the weights `1 / (4 m² - 1)`
sum to `1 / 2`. -/
private theorem pi_mul_sum_Icc_abs_sin_mul_div_le (x : ℝ) (n : ℕ) :
    π * ∑ j ∈ Icc 1 n, |sin (j * x)| / j ≤ 2 * (∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ + log 2 + 2 / n) := by
  have h₀ := (hasSum_cos_two_mul_div_four_mul_sq_sub_one 0).mul_right (-log 2 - 2 / n)
  simp only [mul_zero, cos_zero, sin_zero, abs_zero, sub_zero] at h₀
  have h₁ := hasSum_sum fun j (_ : j ∈ Icc 1 n) ↦
    (hasSum_cos_two_mul_div_four_mul_sq_sub_one (j * x)).div_const (j : ℝ)
  have hval : ∑ j ∈ Icc 1 n, (1 / 2 - π / 4 * |sin (j * x)|) / j =
      (∑ j ∈ Icc 1 n, (j : ℝ)⁻¹) / 2 - π / 4 * ∑ j ∈ Icc 1 n, |sin (j * x)| / j := by
    rw [mul_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  -- Lemma 2 at `2 (m + 1) x`, weighted by `1 / (4 (m + 1)² - 1) > 0`.
  have hterm (m : ℕ) : 1 / (4 * (m + 1) ^ 2 - 1) * (-log 2 - 2 / n) ≤
      ∑ j ∈ Icc 1 n, cos (2 * (m + 1) * (j * x)) / (4 * (m + 1) ^ 2 - 1) / j := by
    have hpos : (0 : ℝ) < 4 * (m + 1) ^ 2 - 1 := by nlinarith [m.cast_nonneg (α := ℝ)]
    have hL2 := (neg_log_two_sub_two_div_lt_sum_Icc_cos_mul_div (2 * (m + 1) * x) n).le
    calc 1 / (4 * (m + 1) ^ 2 - 1) * (-log 2 - 2 / n)
        = (-log 2 - 2 / n) / (4 * (m + 1) ^ 2 - 1) := by ring
      _ ≤ (∑ j ∈ Icc 1 n, cos (j * (2 * (m + 1) * x)) / j) / (4 * (m + 1) ^ 2 - 1) := by
        gcongr
      _ = _ := by
        rw [sum_div]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [show (j : ℝ) * (2 * (m + 1) * x) = 2 * (m + 1) * (j * x) by ring]
        ring
  have hle := hasSum_le hterm h₀ h₁
  rw [hval] at hle
  linarith

/-- **Pomerance's Lemma 3.** For every real `x` and every `n`,
`∑_{j=1}^n |sin (j x)| / j < (2 / π) log n + (2 / π) (γ + log 2 + 3 / n)`, where `γ` is the
Euler–Mascheroni constant. For `n = 0` the sum vanishes and the right side is
`(2 / π) (γ + log 2) > 0`. -/
theorem sum_Icc_abs_sin_mul_div_lt (x : ℝ) (n : ℕ) :
    ∑ j ∈ Icc 1 n, |sin (j * x)| / j <
      2 / π * log n + 2 / π * (eulerMascheroniConstant + log 2 + 3 / n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have := one_half_lt_eulerMascheroniConstant
    simp only [Nat.cast_zero, log_zero, mul_zero, div_zero, add_zero, zero_add]
    have : 0 < log 2 := log_pos one_lt_two
    have := pi_pos
    positivity
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  -- `H_n - log (n + 1) < γ` and `log (n + 1) - log n ≤ 1 / n`.
  have hH : ∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ < log n + eulerMascheroniConstant + 1 / n := by
    have hγ := eulerMascheroniSeq_lt_eulerMascheroniConstant n
    rw [eulerMascheroniSeq, harmonic_eq_sum_Icc] at hγ
    push_cast at hγ
    have hlog := log_le_sub_one_of_pos (x := (n + 1) / n) (by positivity)
    rw [log_div (by positivity) hn₀.ne', add_div, div_self hn₀.ne'] at hlog
    linarith
  calc ∑ j ∈ Icc 1 n, |sin (j * x)| / j
        ≤ 2 / π * (∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ + log 2 + 2 / n) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos, mul_comm]
        exact pi_mul_sum_Icc_abs_sin_mul_div_le x n
    _ < 2 / π * (log n + eulerMascheroniConstant + 1 / n + log 2 + 2 / n) := by
        gcongr
    _ = _ := by ring

end Real
