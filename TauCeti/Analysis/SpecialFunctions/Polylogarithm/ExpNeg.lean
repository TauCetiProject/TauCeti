/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Rogers

/-!
# The dilogarithm in the exponential coordinate

This file studies the real function `F(t) = Li₂(exp (-t))` for `t ≥ 0`. Its derivative for `t > 0`
is `log (1 - exp (-t))`, which is negative and increasing, so `F` is decreasing and convex, from
`F(0) = π² / 6` to the limit `0`.

For `ε > 0` the product `ε ∑_{k = 1}^n log (1 - exp (-ε k))` is a Riemann sum of `F'` on `[0, ε n]`,
which approximates `F(ε n) - F(0)`. So `F` gives the main term of the logarithm of a finite Euler
product as `ε → 0⁺`. For the same reason `F` is the one-variable term of the potential whose
critical points are the solutions of the Nahm equations. Both uses need the inequality between `F`
and its tangents, and the first needs a bound for `F` near its singular point `t = 0`.

## Main definitions

* `TauCeti.Polylog.dilogExpNeg`: the function `t ↦ Li₂(exp (-t))`.

## Main results

* `TauCeti.Polylog.hasDerivAt_dilogExpNeg`: the derivative for `t > 0`.
* `TauCeti.Polylog.antitoneOn_dilogExpNeg`, `TauCeti.Polylog.convexOn_dilogExpNeg`: `F` is
  decreasing and convex on `[0, ∞)`.
* `TauCeti.Polylog.dilogExpNeg_add_log_mul_sub_le`: `F` lies above its tangents.
* `TauCeti.Polylog.pi_sq_div_six_sub_dilogExpNeg_le`:
  `π² / 6 - F(t) ≤ t (π² / 6 + log (1 + 1 / t))` for `t ≥ 0`.
-/

public section

open Real Set

namespace TauCeti.Polylog

/-- The function `t ↦ Li₂(exp (-t))`, the dilogarithm in the exponential coordinate. -/
noncomputable def dilogExpNeg (t : ℝ) : ℝ :=
  (polylog 2 (exp (-t) : ℂ)).re

theorem dilogExpNeg_def (t : ℝ) : dilogExpNeg t = (polylog 2 (exp (-t) : ℂ)).re :=
  (rfl)

/-- `Li₂(exp (-0)) = ζ(2) = π² / 6`. -/
@[simp]
theorem dilogExpNeg_zero : dilogExpNeg 0 = π ^ 2 / 6 := by
  rw [dilogExpNeg_def, neg_zero, exp_zero, Complex.ofReal_one, polylog_two_one]
  norm_cast

@[fun_prop]
theorem continuous_dilogExpNeg : Continuous dilogExpNeg := by
  unfold dilogExpNeg
  exact Complex.continuous_re.comp ((continuous_polylog_ofReal le_rfl).comp (by fun_prop))

theorem dilogExpNeg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ dilogExpNeg t := by
  rw [dilogExpNeg_def]
  exact polylog_ofReal_re_nonneg 2 (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 ht))

/-- For `t > 0` the derivative of `t ↦ Li₂(exp (-t))` is `log (1 - exp (-t))`. -/
theorem hasDerivAt_dilogExpNeg {t : ℝ} (ht : 0 < t) :
    HasDerivAt dilogExpNeg (log (1 - exp (-t))) t := by
  refine ((hasDerivAt_polylog_two_ofReal_re (sub_pos.1 (one_sub_exp_neg_pos ht))
    (exp_pos _).ne').comp t (hasDerivAt_neg t).exp).congr_deriv ?_
  field_simp

/-- The function `t ↦ Li₂(exp (-t))` is decreasing on `[0, ∞)`. -/
theorem antitoneOn_dilogExpNeg : AntitoneOn dilogExpNeg (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) continuous_dilogExpNeg.continuousOn
    (f' := fun t ↦ log (1 - exp (-t))) (fun t ht ↦ ?_) fun t ht ↦ ?_ <;>
    rw [interior_Ici, mem_Ioi] at ht
  · exact (hasDerivAt_dilogExpNeg ht).hasDerivWithinAt
  · exact log_nonpos (one_sub_exp_neg_pos ht).le (sub_le_self _ (exp_pos _).le)

/-- The function `t ↦ Li₂(exp (-t))` is convex on `[0, ∞)`. -/
theorem convexOn_dilogExpNeg : ConvexOn ℝ (Ici 0) dilogExpNeg := by
  have hd {t : ℝ} (ht : t ∈ interior (Ici (0 : ℝ))) :
      HasDerivAt dilogExpNeg (log (1 - exp (-t))) t :=
    hasDerivAt_dilogExpNeg (by simpa using ht)
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) continuous_dilogExpNeg.continuousOn
    (fun t ht ↦ (hd ht).differentiableAt.differentiableWithinAt) fun s hs t ht hst ↦ ?_
  rw [(hd hs).deriv, (hd ht).deriv]
  exact log_le_log (one_sub_exp_neg_pos (by simpa using hs)) (by gcongr)

/-- The function `F(t) = Li₂(exp (-t))` lies above its tangent at every point `s > 0`:
`F(s) + log (1 - exp (-s)) (t - s) ≤ F(t)` for `t ≥ 0`. -/
theorem dilogExpNeg_add_log_mul_sub_le {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    dilogExpNeg s + log (1 - exp (-s)) * (t - s) ≤ dilogExpNeg t := by
  rcases lt_trichotomy s t with h | rfl | h
  · have := convexOn_dilogExpNeg.le_slope_of_hasDerivAt hs.le ht h (hasDerivAt_dilogExpNeg hs)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have := convexOn_dilogExpNeg.slope_le_of_hasDerivAt ht hs.le h (hasDerivAt_dilogExpNeg hs)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-- Near `t = 0` the function `F(t) = Li₂(exp (-t))` differs from `F(0) = π² / 6` by
`O(t log (1 / t))`. The bound `π² / 6 - F(t) ≤ t (π² / 6 + log (1 + 1 / t))` holds for all
`t ≥ 0`. -/
theorem pi_sq_div_six_sub_dilogExpNeg_le {t : ℝ} (ht : 0 ≤ t) :
    π ^ 2 / 6 - dilogExpNeg t ≤ t * (π ^ 2 / 6 + log (1 + 1 / t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  set w := 1 - exp (-t)
  have hw : 0 < w := one_sub_exp_neg_pos ht
  have hwt : w ≤ t := by linarith [one_sub_le_exp_neg t]
  -- Euler's reflection formula: `F(0) - F(t) = Li₂(w) - t log w`.
  have hrefl := rogers_add_rogers_one_sub (exp (-t))
  rw [rogers_def, rogers_def, sub_sub_cancel, ← dilogExpNeg_def, log_exp] at hrefl
  have hLi : (polylog 2 (w : ℂ)).re ≤ t * (π ^ 2 / 6) := by
    have h := polylog_ofReal_re_le_mul le_rfl hw.le (sub_le_self _ (exp_pos (-t)).le)
    have h₁ : (polylog 2 1).re = π ^ 2 / 6 := by
      rw [polylog_two_one]
      norm_cast
    rw [h₁] at h
    exact h.trans (by gcongr)
  have hlog : -log w ≤ log (1 + 1 / t) := by
    rw [← log_inv]
    refine log_le_log (inv_pos.2 hw) (inv_le_of_inv_le₀ (by positivity) ?_)
    have h : exp (-t) ≤ (1 + t)⁻¹ := by
      rw [exp_neg]
      gcongr
      linarith [add_one_le_exp t]
    calc (1 + 1 / t)⁻¹ = 1 - (1 + t)⁻¹ := by field_simp; ring
      _ ≤ w := by linarith
  have := mul_le_mul_of_nonneg_left hlog ht.le
  linarith

end TauCeti.Polylog
