/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Probability.Hazard

/-!
# Comparing Gaussian hazard rates through tail probabilities

Write `T(x) = 1 - Φ(x)` for the standard Gaussian upper tail and `λ(x) = φ(x) / T(x)`
for its hazard rate. The function `λ(x)² + 2 log T(x)` is strictly decreasing on the
whole real line. Consequently, if `x ≤ y` and `T(x) ≤ C T(y)`, then
`λ(y)² - λ(x)² ≤ 2 log C`. In particular, doubling the tail bounds the change in
the squared hazard rate by `log 4`.

This comparison is a scalar ingredient in the planar Gaussian width–perimeter
inequality: it controls differences of inverse squared Mills ratios using a ratio
of Gaussian tail masses. The monotonicity follows from the strict upper bound
`λ′ < 1` supplied by the Mills-ratio estimates.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. **27** (1999), 1922–1938, Lemma 4 and the proof of Theorem 2.
-/

public section

open ProbabilityTheory Real

namespace TauCeti.Probability

private theorem hasDerivAt_gaussianHazard_sq_add_two_mul_log (x : ℝ) :
    HasDerivAt (fun x ↦ gaussianHazard x ^ 2 + 2 * log (1 - cdf (gaussianReal 0 1) x))
      (2 * gaussianHazard x * (gaussianHazard x * (gaussianHazard x - x) - 1)) x := by
  have hlog : HasDerivAt (fun x ↦ log (1 - cdf (gaussianReal 0 1) x))
      (-gaussianHazard x) x := by
    simpa only [gaussianHazard_def, neg_neg] using (hasDerivAt_neg_log_one_sub_cdf
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
      (cdf_gaussianReal_lt_one 0 one_ne_zero x)).fun_neg
  convert ((hasDerivAt_gaussianHazard x).pow 2).add (hlog.const_mul 2) using 1
  ring

/-- The squared standard Gaussian hazard rate plus twice the logarithm of the
upper tail is strictly decreasing on the whole real line. -/
theorem strictAnti_gaussianHazard_sq_add_two_mul_log :
    StrictAnti (fun x ↦ gaussianHazard x ^ 2 + 2 * log (1 - cdf (gaussianReal 0 1) x)) := by
  apply strictAnti_of_hasDerivAt_neg hasDerivAt_gaussianHazard_sq_add_two_mul_log
  intro x
  exact mul_neg_of_pos_of_neg (mul_pos two_pos (gaussianHazard_pos x))
    (sub_neg.mpr (gaussianHazard_mul_sub_lt_one x))

/-- Comparing two standard Gaussian upper tails by a factor `C` bounds the increase
of the squared hazard rate by `2 log C`. The tail comparison and `x ≤ y` already
force `1 ≤ C`, so no separate sign assumption on the multiplier is needed. -/
theorem gaussianHazard_sq_sub_le_two_mul_log {x y C : ℝ} (hxy : x ≤ y)
    (hT : 1 - cdf (gaussianReal 0 1) x ≤ C * (1 - cdf (gaussianReal 0 1) y)) :
    gaussianHazard y ^ 2 - gaussianHazard x ^ 2 ≤ 2 * log C := by
  have hx : 0 < 1 - cdf (gaussianReal 0 1) x :=
    sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero x)
  have hy : 0 < 1 - cdf (gaussianReal 0 1) y :=
    sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero y)
  have hm := strictAnti_gaussianHazard_sq_add_two_mul_log.antitone hxy
  have hlog := log_le_log (div_pos hx hy) ((div_le_iff₀ hy).mpr hT)
  rw [log_div hx.ne' hy.ne'] at hlog
  linarith

end TauCeti.Probability
