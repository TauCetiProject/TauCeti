/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
import TauCeti.Analysis.Complex.Sqrt

/-!
# The branch `(1 - √(1 - z²)) / z`

The equation `G = z (1 + G²) / 2` has at most one solution `G` with `‖G‖ ≤ 1` when `‖z‖ ≤ 1`, namely
`(1 - √(1 - z²)) / z` with the principal square root. This is the generating function of the time
at which a simple random walk first reaches `1`. It has a square-root singularity at `z = 1`: at
the point `exp z`, for `z` in the closed left half-plane, it agrees with `exp (-√(-2 z))` up to an
error of order `z` at the origin. On the imaginary axis this compares a characteristic function
with that of a Lévy law.

## Main results

* `Complex.eq_one_sub_sqrt_div_of_eq_mul_one_add_sq_div_two`: the solution of the quadratic equation
  in the closed unit disc.
* `Complex.isBigO_one_sub_sqrt_div_exp_sub_exp_neg_sqrt`: the expansion at `exp z`.
-/

public section

open Asymptotics Filter Topology

namespace Complex

/-- For `‖z‖ ≤ 1`, a solution of `G = z (1 + G²) / 2` in the closed unit disc is
`(1 - √(1 - z²)) / z`, with the principal square root. At `z = 0` both sides are `0`. -/
theorem eq_one_sub_sqrt_div_of_eq_mul_one_add_sq_div_two {z G : ℂ} (hz : ‖z‖ ≤ 1) (hG : ‖G‖ ≤ 1)
    (h : G = z * (1 + G ^ 2) / 2) : G = (1 - sqrt (1 - z ^ 2)) / z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using h
  -- `1 - z G` is a square root of `1 - z ^ 2` with nonnegative real part.
  have hsq : 1 - z ^ 2 = (1 - z * G) ^ 2 := by linear_combination 2 * z * h
  have hzG : ‖z * G‖ ≤ 1 := (norm_mul_le_of_le hz hG).trans_eq (one_mul 1)
  have hsqrt : sqrt (1 - z ^ 2) = 1 - z * G := by
    rw [hsq]
    rcases ((re_le_norm _).trans hzG).lt_or_eq with hre | hre
    · exact sqrt_sq_of_re_pos (by simpa using hre)
    · have him : (z * G).im = 0 := abs_re_eq_norm.1 <|
        (abs_re_le_norm _).antisymm (by rwa [hre, abs_one])
      rw [show z * G = 1 from Complex.ext (hre.trans one_re.symm) (him.trans one_im.symm)]
      simp
  rw [hsqrt, sub_sub_cancel, mul_div_cancel_left₀ _ hz0]

/-- The explicit form of `isBigO_one_sub_sqrt_div_exp_sub_exp_neg_sqrt`, for `‖z‖ ≤ 1 / 2`. -/
private theorem norm_one_sub_sqrt_div_exp_sub_exp_neg_sqrt_le {z : ℂ} (hz : z.re ≤ 0)
    (hz' : ‖z‖ ≤ 1 / 2) :
    ‖(1 - sqrt (1 - exp z ^ 2)) / exp z - exp (-sqrt (-2 * z))‖ ≤ 14 * ‖z‖ := by
  set a := sqrt (1 - exp z ^ 2)
  set b := sqrt (-2 * z)
  -- The arguments of the two roots differ by the second-order remainder of `exp (2 z)`.
  have hab : ‖a - b‖ ≤ 4 * ‖z‖ := by
    have hdiff : ‖(1 - exp z ^ 2) - -2 * z‖ ≤ 4 * ‖z‖ ^ 2 := by
      have h := norm_exp_sub_one_sub_id_le (x := 2 * z)
        (by rw [norm_mul, Complex.norm_two]; linarith)
      rw [norm_mul, Complex.norm_two, mul_pow] at h
      rw [← exp_natCast_mul, ← norm_neg]
      calc _ = ‖exp (2 * z) - 1 - 2 * z‖ := by congr 1; push_cast; ring
        _ ≤ _ := by linarith
    have hre : √‖z‖ ≤ b.re := by
      have h := sqrt_norm_div_two_le_sqrt_re (z := -2 * z) (by simp; linarith)
      rwa [norm_mul, norm_neg, Complex.norm_two, mul_div_cancel_left₀ _ two_ne_zero] at h
    have hsq : ‖z‖ ≤ √‖z‖ := Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg z])
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [a, b]
    refine le_of_mul_le_mul_right (a := ‖z‖) ?_ (norm_pos_iff.2 hz0)
    calc ‖a - b‖ * ‖z‖ ≤ ‖a - b‖ * b.re := by gcongr; exact hsq.trans hre
      _ ≤ 4 * ‖z‖ ^ 2 := (norm_sqrt_sub_sqrt_mul_sqrt_re_le _ _).trans hdiff
      _ = 4 * ‖z‖ * ‖z‖ := by ring
  have hb : ‖b‖ ^ 2 = 2 * ‖z‖ := by
    rw [← norm_pow, sq_sqrt, norm_mul, norm_neg, Complex.norm_two]
  have hb1 : ‖b‖ ≤ 1 := by nlinarith [norm_nonneg b]
  have ha : ‖1 - a‖ ≤ 4 := by
    have h1 := norm_sub_le (1 : ℂ) a
    have h2 := norm_le_norm_add_norm_sub' a b
    rw [norm_one] at h1
    linarith
  have hexp : ‖exp (-z) - 1‖ ≤ 2 * ‖z‖ := by
    simpa only [norm_neg] using norm_exp_sub_one_le (x := -z) (by rw [norm_neg]; linarith)
  have hexpb : ‖exp (-b) - 1 - -b‖ ≤ 2 * ‖z‖ := by
    simpa only [norm_neg, hb] using norm_exp_sub_one_sub_id_le (x := -b) (by rwa [norm_neg])
  calc ‖(1 - a) / exp z - exp (-b)‖
      = ‖(exp (-z) - 1) * (1 - a) - (a - b) - (exp (-b) - 1 - -b)‖ := by
        rw [div_eq_mul_inv, ← exp_neg]; congr 1; ring
    _ ≤ ‖exp (-z) - 1‖ * ‖1 - a‖ + ‖a - b‖ + ‖exp (-b) - 1 - -b‖ := by
        rw [← norm_mul]
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 2 * ‖z‖ * 4 + 4 * ‖z‖ + 2 * ‖z‖ := by gcongr
    _ = 14 * ‖z‖ := by ring

/-- As `z → 0` in the closed left half-plane, `(1 - √(1 - e^{2z})) / e^z = e^{-√(-2z)} + O(z)`, with
principal square roots. -/
theorem isBigO_one_sub_sqrt_div_exp_sub_exp_neg_sqrt :
    (fun z ↦ (1 - sqrt (1 - exp z ^ 2)) / exp z - exp (-sqrt (-2 * z)))
      =O[𝓝[{z | z.re ≤ 0}] 0] fun z ↦ z := by
  refine .of_bound 14 ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
    with z hz hz'
  exact norm_one_sub_sqrt_div_exp_sub_exp_neg_sqrt_le hz (mem_closedBall_zero_iff.1 hz')

end Complex
