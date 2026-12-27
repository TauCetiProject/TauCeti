/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Inversion
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Rogers

/-!
# The dilogarithm in the exponential coordinate

This file studies the real function `F(t) = Re Li₂(exp (-t))` for `t ∈ ℝ`. For `t ≥ 0` the value
`Li₂(exp (-t))` is real, so `F(t) = Li₂(exp (-t))`. For `t < 0` the argument is larger than `1`, and
`F(t)` is only the real part. The derivative of `F` at `t ≠ 0` is `log |1 - exp (-t)|`. For `t > 0`
this is negative and increasing, so `F` is decreasing and convex on `[0, ∞)`, from
`F(0) = π² / 6` to the limit `0`. The values at negative `t` follow from the inversion formula
`F(t) + F(-t) = π² / 3 - t² / 2`.

For `ε > 0` the product `ε ∑_{k = 1}^n log (1 - exp (-ε k))` is a Riemann sum of `F'` on `[0, ε n]`,
which approximates `F(ε n) - F(0)`. So `F` gives the main term of the logarithm of a finite Euler
product as `ε → 0⁺`. For the same reason `F` is the one-variable term of the potential whose
critical points are the solutions of the Nahm equations. Both uses need the inequality between `F`
and its tangents, and the first needs a bound for `F` near its singular point `t = 0`.

Away from `t = 0` the function `F` is smooth. Its Taylor expansion at a point `s ≠ 0` to third
order, and that of `F'` to first order, give the expansion of the terms of a Nahm sum about the
largest term in Laplace's method.

## Main definitions

* `TauCeti.Polylog.dilogExpNeg`: the function `t ↦ Re Li₂(exp (-t))`.

## Main results

* `TauCeti.Polylog.dilogExpNeg_add_dilogExpNeg_neg`: `F(t) + F(-t) = π² / 3 - t² / 2`.
* `TauCeti.Polylog.hasDerivAt_dilogExpNeg`: the derivative for `t ≠ 0`.
* `TauCeti.Polylog.antitoneOn_dilogExpNeg`, `TauCeti.Polylog.convexOn_dilogExpNeg`: `F` is
  decreasing and convex on `[0, ∞)`.
* `TauCeti.Polylog.dilogExpNeg_add_log_mul_sub_le`: `F` lies above its tangents.
* `TauCeti.Polylog.pi_sq_div_six_sub_dilogExpNeg_le`:
  `π² / 6 - F(t) ≤ t (π² / 6 + log (1 + 1 / t))` for `t ≥ 0`.
* `TauCeti.Polylog.isBigO_log_one_sub_exp_neg_add_sub`,
  `TauCeti.Polylog.isBigO_dilogExpNeg_add_sub`: the first-order expansion of `F'` and the
  third-order expansion of `F` at a point `s ≠ 0`.
-/

public section

open Asymptotics Filter Real Set
open scoped Topology

namespace TauCeti.Polylog

/-- The function `t ↦ Re Li₂(exp (-t))`, the dilogarithm in the exponential coordinate. For `t ≥ 0`
the value `Li₂(exp (-t))` is real. -/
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

/-- The inversion formula of the dilogarithm in the exponential coordinate:
`Re Li₂(exp (-t)) + Re Li₂(exp t) = π² / 3 - t² / 2`. -/
theorem dilogExpNeg_add_dilogExpNeg_neg (t : ℝ) :
    dilogExpNeg t + dilogExpNeg (-t) = π ^ 2 / 3 - t ^ 2 / 2 := by
  wlog ht : t ≤ 0 generalizing t
  · simpa [add_comm] using this (-t) (by linarith)
  rcases ht.eq_or_lt with rfl | ht
  · simp
    ring
  have h := congrArg Complex.re (polylog_two_add_polylog_two_inv (z := (exp (-t) : ℝ)) fun h ↦
    (one_lt_exp_iff.2 (neg_pos.2 ht)).not_ge (by simpa only [Complex.ofReal_re] using h.2.2))
  have hlog : Complex.log (-(exp (-t) : ℝ)) = (-t : ℝ) + π * Complex.I := by
    rw [Complex.log, norm_neg, Complex.norm_real, norm_of_nonneg (exp_pos _).le, log_exp,
      ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (neg_neg_of_pos (exp_pos _))]
  rw [hlog, ← Complex.ofReal_inv, ← exp_neg, Complex.add_re, ← dilogExpNeg_def,
    ← dilogExpNeg_def] at h
  rw [h]
  simp [pow_two, ← Complex.ofReal_ofNat, Complex.div_ofReal_re]
  ring

/-- For `t ≠ 0` the derivative of `t ↦ Re Li₂(exp (-t))` is `log |1 - exp (-t)|`. -/
theorem hasDerivAt_dilogExpNeg {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt dilogExpNeg (log (1 - exp (-t))) t := by
  have hpos {t : ℝ} (ht : 0 < t) : HasDerivAt dilogExpNeg (log (1 - exp (-t))) t := by
    refine ((hasDerivAt_polylog_two_ofReal_re (sub_pos.1 (one_sub_exp_neg_pos ht))
      (exp_pos _).ne').comp t (hasDerivAt_neg t).exp).congr_deriv ?_
    field_simp
  rcases ht.lt_or_gt with ht | ht
  · have h := (((hasDerivAt_id t).pow 2).div_const 2).const_sub (π ^ 2 / 3) |>.sub
      ((hpos (neg_pos.2 ht)).comp t (hasDerivAt_neg t))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun u ↦ ?_)
    · have h₁ : 1 - exp (-t) = -(exp (-t) * (1 - exp t)) := by
        rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero]
        ring
      have h₂ : 1 - exp t ≠ 0 := (sub_pos.2 (exp_lt_one_iff.2 ht)).ne'
      rw [h₁, log_neg_eq_log, log_mul (exp_pos _).ne' h₂, log_exp, neg_neg]
      simp
    · simpa using eq_sub_of_add_eq (dilogExpNeg_add_dilogExpNeg_neg u)
  · exact hpos ht

/-- The function `t ↦ Li₂(exp (-t))` is decreasing on `[0, ∞)`. -/
theorem antitoneOn_dilogExpNeg : AntitoneOn dilogExpNeg (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) continuous_dilogExpNeg.continuousOn
    (f' := fun t ↦ log (1 - exp (-t))) (fun t ht ↦ ?_) fun t ht ↦ ?_ <;>
    rw [interior_Ici, mem_Ioi] at ht
  · exact (hasDerivAt_dilogExpNeg ht.ne').hasDerivWithinAt
  · exact log_nonpos (one_sub_exp_neg_pos ht).le (sub_le_self _ (exp_pos _).le)

/-- The function `t ↦ Li₂(exp (-t))` is convex on `[0, ∞)`. -/
theorem convexOn_dilogExpNeg : ConvexOn ℝ (Ici 0) dilogExpNeg := by
  have hd {t : ℝ} (ht : t ∈ interior (Ici (0 : ℝ))) :
      HasDerivAt dilogExpNeg (log (1 - exp (-t))) t :=
    hasDerivAt_dilogExpNeg (by simpa using ht : 0 < t).ne'
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) continuous_dilogExpNeg.continuousOn
    (fun t ht ↦ (hd ht).differentiableAt.differentiableWithinAt) fun s hs t ht hst ↦ ?_
  rw [(hd hs).deriv, (hd ht).deriv]
  exact log_le_log (one_sub_exp_neg_pos (by simpa using hs)) (by gcongr)

/-- The function `F(t) = Li₂(exp (-t))` lies above its tangent at every point `s > 0`:
`F(s) + log (1 - exp (-s)) (t - s) ≤ F(t)` for `t ≥ 0`. -/
theorem dilogExpNeg_add_log_mul_sub_le {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    dilogExpNeg s + log (1 - exp (-s)) * (t - s) ≤ dilogExpNeg t := by
  simpa [mul_comm] using convexOn_dilogExpNeg.add_le_of_hasFDerivWithinAt hs.le ht
    (hasDerivAt_dilogExpNeg hs.ne').hasFDerivAt.hasFDerivWithinAt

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
    have hnorm : ‖(w : ℂ)‖ = w := Complex.norm_of_nonneg hw.le
    have h := (Complex.re_le_norm _).trans
      (norm_polylog_le_mul le_rfl (hnorm.trans_le (sub_le_self _ (exp_pos (-t)).le)))
    have h₁ : (polylog 2 1).re = π ^ 2 / 6 := by
      rw [polylog_two_one]
      norm_cast
    rw [hnorm, h₁] at h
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

/-! ### Taylor expansions at a point `s ≠ 0` -/

/-- For `t ≠ 0` the derivative of `t ↦ log |1 - exp (-t)|` is `exp (-t) / (1 - exp (-t))`. This is
the second derivative of `t ↦ Re Li₂(exp (-t))`. -/
theorem hasDerivAt_log_one_sub_exp_neg {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t ↦ log (1 - exp (-t))) (exp (-t) / (1 - exp (-t))) t := by
  simpa using ((hasDerivAt_neg t).exp.const_sub 1).log (one_sub_exp_neg_ne_zero ht)

/-- For `t ≠ 0` the derivative of `t ↦ exp (-t) / (1 - exp (-t))` is
`-exp (-t) / (1 - exp (-t)) ^ 2`. This is the third derivative of `t ↦ Re Li₂(exp (-t))`. -/
theorem hasDerivAt_exp_neg_div_one_sub_exp_neg {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t ↦ exp (-t) / (1 - exp (-t))) (-exp (-t) / (1 - exp (-t)) ^ 2) t := by
  have hexp := (hasDerivAt_neg t).exp
  refine (hexp.fun_div (hexp.const_sub 1) (one_sub_exp_neg_ne_zero ht)).congr_deriv ?_
  ring

/-- The function `t ↦ log |1 - exp (-t)|` is smooth at every `s ≠ 0`. -/
theorem contDiffAt_log_one_sub_exp_neg {s : ℝ} (hs : s ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun t ↦ log (1 - exp (-t))) s :=
  ContDiffAt.log (by fun_prop) (one_sub_exp_neg_ne_zero hs)

/-- **The first-order expansion of `F'(t) = log (1 - exp (-t))` at `s ≠ 0`**:
`F'(s + y) = F'(s) + exp (-s) / (1 - exp (-s)) y + O(y ^ 2)`. -/
theorem isBigO_log_one_sub_exp_neg_add_sub {s : ℝ} (hs : s ≠ 0) :
    (fun y ↦ log (1 - exp (-(s + y))) - log (1 - exp (-s)) - exp (-s) / (1 - exp (-s)) * y)
      =O[𝓝 0] fun y ↦ y ^ 2 := by
  refine ((contDiffAt_log_one_sub_exp_neg hs 2).isBigO_sub_sum_iteratedDeriv.comp_tendsto
    (map_add_left_nhds_zero s).le).congr (fun y ↦ ?_) fun y ↦ by simp
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one, (hasDerivAt_log_one_sub_exp_neg hs).deriv, add_sub_cancel_left, smul_eq_mul]
  simp
  ring

/-- **The third-order expansion of `F(t) = Re Li₂(exp (-t))` at `s ≠ 0`**, with the coefficients
`F'(s) = log (1 - exp (-s))`, `F''(s) = exp (-s) / (1 - exp (-s))` and
`F⁽³⁾(s) = -exp (-s) / (1 - exp (-s)) ^ 2`. -/
theorem isBigO_dilogExpNeg_add_sub {s : ℝ} (hs : s ≠ 0) :
    (fun y ↦ dilogExpNeg (s + y) - dilogExpNeg s - (log (1 - exp (-s)) * y +
      exp (-s) / (1 - exp (-s)) * y ^ 2 / 2 + -exp (-s) / (1 - exp (-s)) ^ 2 * y ^ 3 / 6))
      =O[𝓝 0] fun y ↦ y ^ 4 := by
  have hd : iteratedDeriv 2 (fun t ↦ log (1 - exp (-t))) s = -exp (-s) / (1 - exp (-s)) ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine ((hasDerivAt_exp_neg_div_one_sub_exp_neg hs).congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using (hasDerivAt_log_one_sub_exp_neg ht).deriv
  have hu : ∀ᶠ t in 𝓝 s, HasDerivAt dilogExpNeg (log (1 - exp (-t))) t := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using hasDerivAt_dilogExpNeg ht
  refine (((contDiffAt_log_one_sub_exp_neg hs 3).isBigO_sub_sub_sum_iteratedDeriv_of_hasDerivAt
    hu).comp_tendsto (map_add_left_nhds_zero s).le).congr (fun y ↦ ?_) fun y ↦ by simp
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one, (hasDerivAt_log_one_sub_exp_neg hs).deriv, hd, add_sub_cancel_left,
    smul_eq_mul]
  norm_num [Nat.factorial]
  ring

end TauCeti.Polylog
