/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.TruncatedMean
public import TauCeti.Probability.Distributions.Gaussian.TailComparison
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian half-tail comparison

If the standard Gaussian tail at `q` is twice its tail at `p`, then
`p² (4 exp(q² - p²) - 1) < log 4`. This is the scalar comparison used to control the
exceptional large radial gap in the planar Gaussian width–perimeter inequality.

Latała and Oleszkiewicz split the threshold `q` by sign and treat the positive case with
finite numerical cutoffs. The argument here treats every real threshold at once.

The median–mean estimate for the Gaussian conditioned above `q` gives
`p ≤ gaussianHazard q`. Combining it with the logarithmic comparison of squared hazard
rates proves the estimate without numerical cutoff certificates.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Lemma 13.
-/

public section

open ProbabilityTheory Real

namespace TauCeti.Probability

/-- **Gaussian half-tail comparison.** If the upper Gaussian tail at `p` is half the upper
tail at `q`, then `p² (4 exp(q² - p²) - 1) < log 4`. The half-tail equation forces
`0 < p` and `q < p`, so neither is a separate assumption. -/
theorem sq_mul_four_mul_exp_sub_one_lt_log_four_of_half_tail {p q : ℝ}
    (h : 1 - cdf (gaussianReal 0 1) q = 2 * (1 - cdf (gaussianReal 0 1) p)) :
    p ^ 2 * (4 * exp (q ^ 2 - p ^ 2) - 1) < log 4 := by
  have hT := h.symm
  have hpT : 0 < 1 - cdf (gaussianReal 0 1) p :=
    sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero p)
  have hqp : q < p := (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 (by linarith)
  have hp : 0 < p := (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 (by
    rw [cdf_gaussianReal_self 0 one_ne_zero]
    linarith [cdf_gaussianReal_pos 0 one_ne_zero q])
  have hmean := le_gaussianHazard_of_two_mul_one_sub_cdf_eq hT
  have hhazard := strictMono_gaussianHazard hqp
  have hhazardq := gaussianHazard_pos q
  have hratio : gaussianHazard p ^ 2 =
      4 * exp (q ^ 2 - p ^ 2) * gaussianHazard q ^ 2 := by
    have hφ : exp (q ^ 2 - p ^ 2) * gaussianPDFReal 0 1 q ^ 2 =
        gaussianPDFReal 0 1 p ^ 2 := by
      simp only [gaussianPDFReal_zero_one, mul_pow, ← exp_natCast_mul]
      rw [mul_left_comm, ← exp_add]
      congr 2
      ring
    rw [gaussianHazard_def, gaussianHazard_def, ← hT, div_pow, ← hφ]
    generalize 1 - cdf (gaussianReal 0 1) p = T
    ring
  have hfactor : 0 ≤ 4 * exp (q ^ 2 - p ^ 2) - 1 := by
    have hprod : 0 ≤ (4 * exp (q ^ 2 - p ^ 2) - 1) * gaussianHazard q ^ 2 := by
      rw [sub_mul, one_mul, ← hratio]
      exact sub_nonneg.mpr (pow_le_pow_left₀ hhazardq.le hhazard.le 2)
    exact nonneg_of_mul_nonneg_left hprod (sq_pos_of_pos hhazardq)
  have hlog := strictAnti_gaussianHazard_sq_add_two_mul_log hqp
  dsimp only at hlog
  rw [← hT, log_mul (by norm_num : (2 : ℝ) ≠ 0) hpT.ne'] at hlog
  have hgap : gaussianHazard p ^ 2 - gaussianHazard q ^ 2 < log 4 := by
    rw [log_four_eq]
    linarith
  calc
    p ^ 2 * (4 * exp (q ^ 2 - p ^ 2) - 1) ≤
        gaussianHazard q ^ 2 * (4 * exp (q ^ 2 - p ^ 2) - 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hmean 2) hfactor
    _ = gaussianHazard p ^ 2 - gaussianHazard q ^ 2 := by rw [hratio]; ring
    _ < log 4 := hgap

end TauCeti.Probability
