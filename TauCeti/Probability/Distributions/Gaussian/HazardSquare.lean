/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds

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
  have hlower := three_mul_add_sqrt_sq_add_eight_div_four_lt_gaussianHazard x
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
  gcongr; nlinarith

/-- The squared standard Gaussian hazard minus the squared argument is strictly increasing
on the whole real line. -/
theorem strictMono_gaussianHazard_sq_sub_sq :
    StrictMono (fun x ↦ gaussianHazard x ^ 2 - x ^ 2) := by
  refine strictMono_of_hasDerivAt_pos
    (fun x ↦ (hasDerivAt_gaussianHazard x).fun_pow 2 |>.fun_sub (hasDerivAt_pow 2 x))
    fun x ↦ ?_
  norm_num
  nlinarith [lt_gaussianHazard_sq_mul_sub x]

/-- A rational lower bound at the endpoint used in the squared-hazard comparison. -/
private theorem gaussianHazard_three_halves_gt :
    31 / 16 < gaussianHazard (3 / 2) := by
  -- Combine an upper bound on √(2π), a lower bound on exp(-9/8), and an upper
  -- bound on the tail multiplied by √(2π).
  have hπ : √(2 * π) < 250663 / 100000 :=
    ((lt_inv_comm₀ (by norm_num) (by positivity)).1
      Real.inv_sqrt_two_mul_pi_gt_d8).trans (by norm_num)
  have he : (76241435 : ℝ) / 234881024 ≤ exp (-9 / 8) := by
    convert Real.sum_le_exp_of_even (n := 8) (by decide) (-9 / 8) using 1
    norm_num [Finset.sum_range_succ]
  -- 1823572851897 / 1679399321600 is 3/2 times the eight-term alternating
  -- CDF sum at r = 3/2, before division by √(2π).
  have hc : (1823572851897 : ℝ) / 1679399321600 / √(2 * π) ≤
      cdf (gaussianReal 0 1) (3 / 2) - 1 / 2 := by
    convert mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half
      (r := 3 / 2) (by norm_num) (by norm_num) 4 using 1
    norm_num [Finset.sum_range_succ]
    ring
  have hs : 0 < √(2 * π) := by positivity
  have hc' : (1 - cdf (gaussianReal 0 1) (3 / 2)) * √(2 * π) ≤
      √(2 * π) / 2 - 1823572851897 / 1679399321600 := by
    rw [div_le_iff₀ hs] at hc
    nlinarith only [hc]
  have hpdf : √(2 * π) * gaussianPDFReal 0 1 (3 / 2) = exp (-9 / 8) := by
    convert (exp_neg_sq_div_two_eq_mul_gaussianPDFReal (3 / 2)).symm using 1
    norm_num
  rw [gaussianHazard_def, lt_div_iff₀
    (sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero (3 / 2)))]
  apply (mul_lt_mul_iff_left₀ hs).1
  rw [mul_comm (gaussianPDFReal 0 1 (3 / 2)), hpdf]
  nlinarith only [hπ, he, hc']

/-- Beyond `3/2`, the inverse squared Mills ratio exceeds the squared argument by more
than `3/2`. This is the numerical cutoff in the Gaussian strip comparison. -/
theorem three_halves_lt_gaussianHazard_sq_sub_sq {x : ℝ} (hx : 3 / 2 ≤ x) :
    3 / 2 < gaussianHazard x ^ 2 - x ^ 2 := by
  have h0 := gaussianHazard_three_halves_gt
  have hm := strictMono_gaussianHazard_sq_sub_sq.monotone hx
  nlinarith [gaussianHazard_pos (3 / 2)]

end TauCeti.Probability
