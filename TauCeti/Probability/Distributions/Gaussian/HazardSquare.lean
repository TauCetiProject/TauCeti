/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Analysis.SpecialFunctions.Erf.Inequalities
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The squared Gaussian hazard minus the squared argument

For the standard Gaussian hazard rate `λ`, the function `λ(x)² − x²` is strictly
increasing on the whole real line. Beyond `3/2`
it exceeds `3/2`. Equivalently, the inverse squared Mills ratio exceeds
`x² + 3/2` there. This estimate controls the range of the scalar exponential
comparison used in the planar Gaussian width–perimeter inequality.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Lemma 2.

The monotonicity proof uses `TauCeti.Real.millsRatio_lt_two_div` (DLMF 7.8.4),
the existing bound for the error-function Mills ratio.
-/

public section

noncomputable section

open Real Set ProbabilityTheory

namespace TauCeti.Probability

/-- The cubic hazard expression governing the derivative of `λ(x)² − x²` exceeds `x`. -/
theorem lt_gaussianHazard_sq_mul_sub (x : ℝ) :
    x < gaussianHazard x ^ 2 * (gaussianHazard x - x) := by
  have hpos := gaussianHazard_pos x
  rcases le_or_gt x 0 with hx | hx
  · have := gaussianHazard_mul_sub_pos x
    nlinarith [mul_pos hpos this]
  have hs : √(x ^ 2 + 8) ^ 2 = x ^ 2 + 8 := sq_sqrt (by positivity)
  have hsp : 0 < √(x ^ 2 + 8) := sqrt_pos.2 (by positivity)
  have hscale : √(x ^ 2 + 8) = √2 * √((x / √2) ^ 2 + 4) := by
    rw [← sqrt_mul zero_le_two]
    congr 1
    rw [div_pow, sq_sqrt zero_le_two]
    ring
  have hb := Real.millsRatio_lt_two_div (x := x / √2)
    (by linarith [div_pos hx (sqrt_pos.2 zero_lt_two), sqrt_pos.2 zero_lt_two])
  rw [lt_div_iff₀ (by positivity)] at hb
  have hr : millsRatio x * (3 * x + √(x ^ 2 + 8)) < 4 := by
    have he : millsRatio x = √2 * (√π / 2 * exp ((x / √2) ^ 2) *
        TauCeti.Real.erfc (x / √2)) := by
      rw [millsRatio_eq_mul_erfc, sqrt_mul zero_le_two]
      ring
    have hsum : 3 * x + √(x ^ 2 + 8) = √2 * (3 * (x / √2) +
        √((x / √2) ^ 2 + 4)) := by
      rw [hscale]
      field_simp
    rw [he, hsum, mul_mul_mul_comm, ← pow_two, sq_sqrt zero_le_two]
    linarith
  have hinv : millsRatio x * gaussianHazard x = 1 := by
    rw [← inv_millsRatio, mul_inv_cancel₀ (millsRatio_pos x).ne']
  have hlower : 3 * x + √(x ^ 2 + 8) < 4 * gaussianHazard x := by
    have hh := mul_lt_mul_of_pos_right hr hpos
    rw [mul_right_comm, hinv, one_mul] at hh
    exact hh
  -- The two positive quantities below have squared difference exactly 32.
  have halg : x * (x ^ 2 + 6) < (x ^ 2 + 2) * √(x ^ 2 + 8) := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).1
    nlinarith only [show ((x ^ 2 + 2) * √(x ^ 2 + 8)) ^ 2 -
      (x * (x ^ 2 + 6)) ^ 2 = 32 by linear_combination (x ^ 2 + 2) ^ 2 * hs]
  have hbase : x < ((3 * x + √(x ^ 2 + 8)) / 4) ^ 2 *
      ((3 * x + √(x ^ 2 + 8)) / 4 - x) := by
    nlinarith only [halg, show 16 * (((3 * x + √(x ^ 2 + 8)) / 4) ^ 2 *
      ((3 * x + √(x ^ 2 + 8)) / 4 - x) - x) =
      (x ^ 2 + 2) * √(x ^ 2 + 8) - x * (x ^ 2 + 6) by
        linear_combination (5 * x + √(x ^ 2 + 8)) / 4 * hs]
  refine hbase.trans_le ?_
  gcongr <;> nlinarith

/-- The squared standard Gaussian hazard minus the squared argument is strictly increasing
on the whole real line. -/
theorem strictMono_gaussianHazard_sq_sub_sq :
    StrictMono (fun x ↦ gaussianHazard x ^ 2 - x ^ 2) := by
  apply strictMono_of_deriv_pos
  intro x
  have hd := (hasDerivAt_gaussianHazard x).fun_pow 2 |>.fun_sub (hasDerivAt_pow 2 x)
  rw [hd.deriv]
  norm_num
  nlinarith [lt_gaussianHazard_sq_mul_sub x]

/-- A rational lower bound at the endpoint used in the squared-hazard comparison. -/
private theorem gaussianHazard_three_halves_gt :
    31 / 16 < gaussianHazard (3 / 2) := by
  have hπ : √(2 * π) < 250663 / 100000 := by
    have hs := sq_sqrt (by positivity : 0 ≤ 2 * π)
    have hp := Real.pi_lt_d6
    nlinarith [sqrt_nonneg (2 * π)]
  have he := Real.sum_le_exp_of_even (n := 8) (by decide) (-9 / 8)
  norm_num [Finset.sum_range_succ] at he
  have hc := mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half
    (r := 3 / 2) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at hc
  have hs : 0 < √(2 * π) := by positivity
  have hc' : (1 - cdf (gaussianReal 0 1) (3 / 2)) * √(2 * π) ≤
      √(2 * π) / 2 - 1823572851897 / 1679399321600 := by
    rw [div_mul_eq_mul_div, ← sqrt_mul zero_le_two, div_le_iff₀ hs] at hc
    nlinarith
  rw [gaussianHazard_def, lt_div_iff₀
    (sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero (3 / 2))),
    gaussianPDFReal_zero_one]
  rw [← mul_lt_mul_iff_left₀ hs]
  norm_num
  field_simp
  rw [sqrt_mul zero_le_two] at hc' hπ
  nlinarith

/-- Beyond `3/2`, the inverse squared Mills ratio exceeds the squared argument by more
than `3/2`. This is the numerical cutoff in the Gaussian strip comparison. -/
theorem three_halves_lt_gaussianHazard_sq_sub_sq {x : ℝ} (hx : 3 / 2 ≤ x) :
    3 / 2 < gaussianHazard x ^ 2 - x ^ 2 := by
  have h0 := gaussianHazard_three_halves_gt
  have hm := strictMono_gaussianHazard_sq_sub_sq.monotone hx
  nlinarith [gaussianHazard_pos (3 / 2)]

end TauCeti.Probability
