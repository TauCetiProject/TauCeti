/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral

/-!
# The smooth-transition primitive along the end at `∞`

Exponents of weights on spheres with ends, such as those conjugating the formal adjoints of
quadratic model Floer operators to the Cauchy–Riemann operator, are sums of terms
`±b G(±s - 1)` in the longitudinal coordinates `s` of the ends, where `G` is the primitive of the
smooth transition vanishing on `(-∞, 0]` (`TauCeti.smoothTransitionIntegral`). This file bounds the
term of the end at `∞`: for a slope `b ≥ -2π` it is at most `log (1 + |w|)`
(`TauCeti.ThricePuncturedSphere.Puncture.neg_mul_smoothTransitionIntegral_endCoord_inf_le_log`),
since `-s_∞ = log |w / 2| / 2π` there.
-/

public section

open Real

namespace TauCeti.ThricePuncturedSphere.Puncture

/-- **The output end term of the model exponents.** For a slope `b ≥ -2π`, the term
`-b G(-s_∞ - 1)` of the output end at `∞` is at most `log (1 + |w|)`, where `s_∞` is the
longitudinal coordinate of that end, so that `-s_∞ = log |w / 2| / 2π`, and `G` is the primitive
of the smooth transition vanishing on `(-∞, 0]` (`TauCeti.smoothTransitionIntegral`). -/
theorem neg_mul_smoothTransitionIntegral_endCoord_inf_le_log {b : ℝ} (hb : -(2 * π) ≤ b)
    (w : ℂ) : -(b * smoothTransitionIntegral (-(inf.endCoord w).re - 1)) ≤ Real.log (1 + ‖w‖) := by
  rw [← neg_mul, re_endCoord, endCenter_inf, endScale_inf, sub_zero, neg_div, neg_neg]
  set x := Real.log ‖w / 2‖ / (2 * π) - 1
  have hlog : 0 ≤ Real.log (1 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
  rcases le_total 0 (-b) with - | hb'
  · have hlw : Real.log ‖w / 2‖ ≤ Real.log (1 + ‖w‖) := by
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      · refine Real.log_le_log (norm_pos_iff.2 (div_ne_zero hw0 two_ne_zero)) ?_
        rw [norm_div, Complex.norm_two]
        linarith [norm_nonneg w]
    have hx : 2 * π * max x 0 ≤ Real.log (1 + ‖w‖) := by
      rcases le_total x 0 with h | h
      · simpa [max_eq_right h] using hlog
      · rw [max_eq_left h]
        have := Real.pi_pos
        calc 2 * π * x = Real.log ‖w / 2‖ - 2 * π := by simp only [x]; field_simp
          _ ≤ Real.log (1 + ‖w‖) := by linarith
    calc -b * smoothTransitionIntegral x ≤ 2 * π * max x 0 :=
          mul_le_mul (by linarith) (smoothTransitionIntegral_le_max x)
            (smoothTransitionIntegral_nonneg x) (by positivity)
      _ ≤ Real.log (1 + ‖w‖) := hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hb' (smoothTransitionIntegral_nonneg x)).trans hlog

end TauCeti.ThricePuncturedSphere.Puncture
