/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A globally smooth extension of the principal logarithm near `1`

The principal logarithm `Complex.log` is smooth on the slit plane only. Damping `z - 1` by a bump
function about `1` gives `Complex.logNearOne`, a real-smooth function on all of `ℂ` that is the
principal logarithm on the closed disc of radius `1 / 4` about `1`. Postcomposing with it turns a
logarithm near a point into a smooth map defined everywhere, which is how the branch of the
logarithm of a function is compared with that of a nearby function.

## Main definitions

* `Complex.logNearOne`: `log (1 + φ z * (z - 1))` for a bump function `φ` equal to `1` on the
  closed disc of radius `1 / 4` about `1` and supported in the disc of radius `1 / 2`.

## Main results

* `Complex.contDiff_logNearOne`: `logNearOne` is real-smooth on `ℂ`.
* `Complex.logNearOne_eq`: `logNearOne z = log z` for `‖z - 1‖ ≤ 1 / 4`.
* `Complex.exp_add_logNearOne`: near a logarithm `w₀` of `z₀`, `w₀ + logNearOne (z * exp (-w₀))`
  is a logarithm of `z`.
-/

public section

noncomputable section

open scoped ContDiff

namespace Complex

/-- A bump function on `ℂ`, equal to `1` on the closed disc of radius `1 / 4` about `1` and
supported in the disc of radius `1 / 2`. -/
private def bumpOne : ContDiffBump (1 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- A real-smooth function on `ℂ` which is the principal logarithm near `1`
(`Complex.logNearOne_eq`): the logarithm of `1 + φ z * (z - 1)` for a bump function `φ` about
`1`. -/
def logNearOne (z : ℂ) : ℂ := log (1 + (bumpOne z : ℂ) * (z - 1))

private theorem one_add_bumpOne_mem_slitPlane (z : ℂ) :
    1 + (bumpOne z : ℂ) * (z - 1) ∈ slitPlane := by
  have hlt : ‖(bumpOne z : ℂ) * (z - 1)‖ < 1 := by
    by_cases hz : dist z 1 < 1 / 2
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg bumpOne.nonneg, ← dist_eq_norm]
      calc bumpOne z * dist z 1 ≤ 1 * dist z 1 :=
            mul_le_mul_of_nonneg_right bumpOne.le_one dist_nonneg
        _ < 1 := by linarith
    · rw [bumpOne.zero_of_le_dist (not_lt.1 hz)]
      simp
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have := neg_abs_le ((bumpOne z : ℂ) * (z - 1)).re
  rw [add_re, one_re]
  linarith [abs_re_le_norm ((bumpOne z : ℂ) * (z - 1))]

/-- `Complex.logNearOne` is real-smooth on all of `ℂ`. -/
theorem contDiff_logNearOne : ContDiff ℝ ∞ logNearOne := by
  have hb : ContDiff ℝ ∞ fun z : ℂ ↦ (bumpOne z : ℂ) :=
    ofRealCLM.contDiff.comp bumpOne.contDiff
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  exact (ContDiffAt.restrict_scalars ℝ (contDiffAt_log (one_add_bumpOne_mem_slitPlane z))).comp z
    (contDiff_const.add (hb.mul (contDiff_id.sub contDiff_const))).contDiffAt

/-- `Complex.logNearOne` is the principal logarithm on the closed disc of radius `1 / 4`
about `1`. -/
theorem logNearOne_eq {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) : logNearOne z = log z := by
  rw [logNearOne, bumpOne.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_eq_norm])]
  simp

/-- Near a logarithm `w₀` of `z₀`, the function `z ↦ w₀ + logNearOne (z * exp (-w₀))` is a
logarithm of `z`, for `z` within `‖z₀‖ / 4` of `z₀` (such `z` is nonzero). -/
theorem exp_add_logNearOne {z z₀ w₀ : ℂ} (hw₀ : exp w₀ = z₀) (h : dist z z₀ < ‖z₀‖ / 4) :
    exp (w₀ + logNearOne (z * exp (-w₀))) = z := by
  have hz₀ : z₀ ≠ 0 := hw₀ ▸ exp_ne_zero w₀
  have hz : z ≠ 0 := by
    rintro rfl
    rw [dist_zero_left] at h
    linarith [norm_nonneg z₀]
  have hinv : exp (-w₀) = z₀⁻¹ := by rw [exp_neg, hw₀]
  have hn : ‖z * exp (-w₀) - 1‖ ≤ 1 / 4 := by
    rw [dist_eq_norm] at h
    rw [hinv, show z * z₀⁻¹ - 1 = (z - z₀) / z₀ by field_simp, norm_div,
      div_le_iff₀ (norm_pos_iff.2 hz₀)]
    linarith
  rw [exp_add, logNearOne_eq hn, exp_log (mul_ne_zero hz (exp_ne_zero _)), hw₀, hinv]
  field_simp

end Complex
