/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The moving saddle cutoff in Atkinson's formula

The second finite sum in Atkinson's formula ends where the moving saddle reaches the
lower endpoint of the integral. With height `T` and squared lower endpoint `b`, this is
`(√(b + 2 * T / π) - √b)² / 4`.

This file characterizes the cutoff by the saddle condition, retaining equality at the
endpoint. It also proves continuity, scaling, strict decrease in `b`, and bounds when
`b / T` ranges over a fixed positive interval. In particular, a sum truncated here has
no zero denominator `log (T / (2 * π * n))`.

## References

* A. Simonič and V. V. Starichkova, *Atkinson's formula for the mean square of ζ(s)
  with an explicit error term*, arXiv:2105.06821v3, (8), Proposition 3 and (100)–(102).
  The variable `b` here corresponds to `N + 1/2` in their formula (8).
-/

public section

namespace TauCeti.atkinson

open Real Set

/-- The upper summation cutoff determined by the moving saddle and the squared lower
endpoint `b`. Its analytic domain is `T > 0`, `b > 0`. -/
noncomputable def cutoff (T b : ℝ) : ℝ :=
  (√(b + 2 * T / π) - √b) ^ 2 / 4

/-- The explicit square-root expression for the cutoff. -/
theorem cutoff_def (T b : ℝ) :
    cutoff T b = (√(b + 2 * T / π) - √b) ^ 2 / 4 := (rfl)

/-- The totalized cutoff is nonnegative, even outside its analytic domain. -/
theorem cutoff_nonneg (T b : ℝ) : 0 ≤ cutoff T b := by
  rw [cutoff_def]
  positivity

/-- At height zero the cutoff vanishes. -/
@[simp] theorem cutoff_zero (b : ℝ) : cutoff 0 b = 0 := by
  simp [cutoff_def]

/-- Positive height gives a positive cutoff for every nonnegative squared endpoint. -/
theorem cutoff_pos {T b : ℝ} (hT : 0 < T) (hb : 0 ≤ b) : 0 < cutoff T b := by
  have h : √b < √(b + 2 * T / π) := sqrt_lt_sqrt hb (lt_add_of_pos_right b (by positivity))
  rw [cutoff_def]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr h)) (by norm_num)

/-- The cutoff varies continuously in both real parameters. -/
theorem continuous_cutoff : Continuous (fun p : ℝ × ℝ ↦ cutoff p.1 p.2) := by
  unfold cutoff
  fun_prop

/-- The square-root difference is twice the square root of the cutoff. -/
theorem two_mul_sqrt_cutoff {T b : ℝ} (hT : 0 ≤ T) :
    2 * √(cutoff T b) = √(b + 2 * T / π) - √b := by
  have hd : 0 ≤ √(b + 2 * T / π) - √b :=
    sub_nonneg.mpr (sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
  rw [cutoff_def, sqrt_div (sq_nonneg _), sqrt_sq hd]
  norm_num
  ring

/-- The positive root determining the cutoff satisfies the saddle's quadratic equation. -/
theorem sub_cutoff_eq_sqrt_mul_sqrt {T b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) :
    T / (2 * π) - cutoff T b = √b * √(cutoff T b) := by
  have hd := two_mul_sqrt_cutoff (b := b) hT
  have harg : 0 ≤ b + 2 * T / π := by positivity
  have h₁ := sq_sqrt harg
  have h₂ := sq_sqrt hb
  have h₃ := sq_sqrt (cutoff_nonneg T b)
  have heq : (2 * √(cutoff T b) + √b) ^ 2 = b + 2 * T / π := by
    rw [hd]
    simpa using h₁
  have hdiv : 2 * T / π = 4 * (T / (2 * π)) := by ring
  rw [hdiv] at heq
  nlinarith

/-- The cutoff lies strictly below the singular endpoint of the logarithmic denominator. -/
theorem cutoff_lt {T b : ℝ} (hT : 0 < T) (hb : 0 < b) :
    cutoff T b < T / (2 * π) := by
  have h := sub_cutoff_eq_sqrt_mul_sqrt hT.le hb.le
  have hp := mul_pos (sqrt_pos.mpr hb) (sqrt_pos.mpr (cutoff_pos hT hb.le))
  linarith

/-- The exact endpoint equation, with no division by a possible saddle index. -/
theorem sub_cutoff_sq {T b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) :
    (T / (2 * π) - cutoff T b) ^ 2 = b * cutoff T b := by
  rw [sub_cutoff_eq_sqrt_mul_sqrt hT hb, mul_pow,
    sq_sqrt hb, sq_sqrt (cutoff_nonneg T b)]

/-- The inclusive cutoff is exactly the condition that the saddle lies beyond the
lower endpoint. The strict inequality excludes the zero logarithmic denominator. -/
theorem le_cutoff_iff {T b n : ℝ} (hT : 0 < T) (hb : 0 < b) (hn : 0 < n) :
    n ≤ cutoff T b ↔ n < T / (2 * π) ∧ b ≤ (T / (2 * π) - n) ^ 2 / n := by
  have hzu := cutoff_lt hT hb
  have heq := sub_cutoff_sq hT.le hb.le
  rw [le_div_iff₀ hn]
  constructor
  · intro hnz
    refine ⟨hnz.trans_lt hzu, ?_⟩
    have hcoef : 0 ≤ 2 * (T / (2 * π)) + b - n - cutoff T b := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr hnz) hcoef
    nlinarith
  · rintro ⟨hnu, hineq⟩
    by_contra! hzn
    have hcoef : 0 < 2 * (T / (2 * π)) + b - n - cutoff T b := by linarith
    have hp := mul_pos (sub_pos.mpr hzn) hcoef
    nlinarith

/-- Strictly exceeding the cutoff means either that there is no positive saddle or
that the saddle is strictly before the lower endpoint. -/
theorem cutoff_lt_iff {T b n : ℝ} (hT : 0 < T) (hb : 0 < b) (hn : 0 < n) :
    cutoff T b < n ↔ T / (2 * π) ≤ n ∨ (T / (2 * π) - n) ^ 2 / n < b := by
  simpa only [not_le, not_and_or, not_lt] using (le_cutoff_iff hT hb hn).not

/-- In square-root coordinates the cutoff tests the actual saddle position. -/
theorem le_cutoff_iff_sqrt_le {T b n : ℝ} (hT : 0 < T) (hb : 0 < b) (hn : 0 < n) :
    n ≤ cutoff T b ↔ n < T / (2 * π) ∧ √b ≤ (T / (2 * π) - n) / √n := by
  rw [le_cutoff_iff hT hb hn]
  have hsn := sqrt_pos.mpr hn
  have hsn2 := sq_sqrt hn.le
  have hsb := sqrt_nonneg b
  have hsb2 := sq_sqrt hb.le
  constructor
  · rintro ⟨hnu, h⟩
    refine ⟨hnu, (le_div_iff₀ hsn).mpr ?_⟩
    rw [le_div_iff₀ hn] at h
    nlinarith [sq_nonneg (√b * √n + (T / (2 * π) - n))]
  · rintro ⟨hnu, h⟩
    refine ⟨hnu, (le_div_iff₀ hn).mpr ?_⟩
    rw [le_div_iff₀ hsn] at h
    have hdiff : 0 ≤ T / (2 * π) - n - √b * √n := by linarith
    have hsum : 0 ≤ T / (2 * π) - n + √b * √n := by positivity
    nlinarith [mul_nonneg hsb hsn.le, mul_nonneg hdiff hsum]

/-- Increasing the squared lower endpoint strictly lowers the cutoff at positive height. -/
theorem strictAntiOn_cutoff {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (cutoff T) (Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have hz₂ := cutoff_pos hT hb₂.le
  have hu₂ := cutoff_lt hT hb₂
  have heq₂ := sub_cutoff_sq hT.le hb₂.le
  have hle : cutoff T b₂ ≤ cutoff T b₁ := by
    apply (le_cutoff_iff hT hb₁ hz₂).mpr
    exact ⟨hu₂, (le_div_iff₀ hz₂).mpr (by nlinarith)⟩
  refine lt_of_le_of_ne hle ?_
  intro heq
  have heq₁ := sub_cutoff_sq hT.le hb₁.le
  rw [← heq] at heq₁
  nlinarith [mul_pos (sub_pos.mpr hlt) hz₂]

/-- Scaling height and squared endpoint by a common nonnegative factor scales the cutoff
by that factor. No domain condition on the unscaled parameters is needed. -/
theorem cutoff_mul {c : ℝ} (hc : 0 ≤ c) (T b : ℝ) :
    cutoff (c * T) (c * b) = c * cutoff T b := by
  have heq : c * b + 2 * (c * T) / π = c * (b + 2 * T / π) := by ring
  rw [cutoff_def, cutoff_def, heq, sqrt_mul hc, sqrt_mul hc, ← mul_sub, mul_pow,
    sq_sqrt hc]
  ring

/-- The normalized cutoff depends only on the ratio of squared endpoint to height. -/
theorem cutoff_eq_mul_cutoff_one {T : ℝ} (hT : 0 < T) (b : ℝ) :
    cutoff T b = T * cutoff 1 (b / T) := by
  simpa only [mul_one, mul_div_cancel₀ _ hT.ne'] using cutoff_mul hT.le 1 (b / T)

/-- If the squared endpoint lies between two positive multiples of the height, the
cutoff lies between the corresponding fixed positive multiples of the height. -/
theorem cutoff_bounds_of_mul_le {T b A B : ℝ} (hT : 0 < T) (hA : 0 < A)
    (hlower : A * T ≤ b) (hupper : b ≤ B * T) :
    cutoff 1 B * T ≤ cutoff T b ∧ cutoff T b ≤ cutoff 1 A * T := by
  have hb : 0 < b := (mul_pos hA hT).trans_le hlower
  have hB : 0 < B := pos_of_mul_pos_left (hb.trans_le hupper) hT.le
  have hanti := (strictAntiOn_cutoff hT).antitoneOn
  have hlo := hanti hb (mul_pos hB hT) hupper
  have hhi := hanti (mul_pos hA hT) hb hlower
  have hscale (a : ℝ) : cutoff T (a * T) = cutoff 1 a * T := by
    simpa only [mul_one, mul_comm] using cutoff_mul hT.le 1 a
  rw [hscale] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- The logarithmic denominator of each positive index included by the cutoff is
strictly positive. -/
theorem log_div_pos_of_le_cutoff {T b n : ℝ} (hT : 0 < T) (hb : 0 < b)
    (hn : 0 < n) (hcut : n ≤ cutoff T b) : 0 < log (T / (2 * π * n)) := by
  apply log_pos
  apply (one_lt_div (by positivity : 0 < 2 * π * n)).mpr
  have h := hcut.trans_lt (cutoff_lt hT hb)
  rw [lt_div_iff₀ (by positivity : 0 < 2 * π)] at h
  nlinarith

/-- The saddle at the cutoff is exactly the lower endpoint, rather than a discarded
boundary case. -/
theorem saddle_cutoff_eq {T b : ℝ} (hT : 0 < T) (hb : 0 ≤ b) :
    (T / (2 * π) - cutoff T b) / √(cutoff T b) = √b := by
  rw [sub_cutoff_eq_sqrt_mul_sqrt hT.le hb,
    mul_div_cancel_right₀ _ (sqrt_pos.mpr (cutoff_pos hT hb)).ne']

/-- At height `4π` and squared endpoint `1`, the cutoff includes the index `1`. -/
theorem cutoff_four_pi_one : cutoff (4 * π) 1 = 1 := by
  have h : 2 * (4 * π) / π = (8 : ℝ) := by field_simp; ring
  norm_num [cutoff_def, h]

/-- At height `12π` and squared endpoint `1`, the cutoff is `4`. -/
theorem cutoff_twelve_pi_one : cutoff (12 * π) 1 = 4 := by
  have h : 2 * (12 * π) / π = (24 : ℝ) := by field_simp; ring
  norm_num [cutoff_def, h]

end TauCeti.atkinson
