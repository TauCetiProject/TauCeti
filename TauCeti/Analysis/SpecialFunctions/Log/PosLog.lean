/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Bounds for the positive part of the logarithm

On `[0, ∞)` the positive part of the logarithm lies below the line `x ↦ exp (-1) * x`, which is
tangent to `log` at `x = e`. Integrated against a probability measure, this linear bound is what
controls the mean of `log⁺` by `log⁺` of the mean up to the additive constant `exp (-1)`.

The positive part of the logarithm is `1`-Lipschitz on all of `ℝ`: it is `log (max 1 |x|)`, and
`log` is `1`-Lipschitz on `[1, ∞)` (`Real.abs_log_sub_log_le`).

Off the unit circle, `-log ‖1 - w‖` for complex `w` is at most the logarithmic singularity
`log⁺ (1 / |1 - ‖w‖|)` of the modulus. Summed over the zeros of a product, this is the
singularity that a choice of good radius has to control.

For a fixed `y ≥ 0` the function `x ↦ x * (1 + log⁺ (y / x))` is nondecreasing on `[0, ∞)`,
although `log⁺ (y / x)` is nonincreasing. This is the right-hand side of logarithmic interpolation
inequalities, where `x` is a weak norm and `y` a strong norm, so both norms may be replaced there
by upper bounds.

## Main results

* `Real.posLog_le_exp_neg_one_mul`: `log⁺ x ≤ exp (-1) * x` for `0 ≤ x`.
* `Real.lipschitzWith_posLog`: `|log⁺ x - log⁺ y| ≤ |x - y|`.
* `Real.mul_one_add_posLog_div_mono`: `x * (1 + log⁺ (y / x)) ≤ x' * (1 + log⁺ (y' / x'))` for
  `0 ≤ x ≤ x'` and `0 ≤ y ≤ y'`.
* `Real.mul_one_add_posLog_div_le_one_add`: `x * (1 + log⁺ (y / x)) ≤ 1 + x * (1 + log⁺ y)` for
  `0 ≤ x`.
* `Complex.neg_log_norm_one_sub_le_posLog_one_div_abs_one_sub_norm`:
  `-log ‖1 - w‖ ≤ log⁺ (1 / |1 - ‖w‖|)` for `‖w‖ ≠ 1`.
-/

public section

namespace Real

/-- The positive part of the logarithm is at most `exp (-1)` times its argument on `[0, ∞)`:
the line through the origin tangent to `log` touches it at `x = e`. -/
theorem posLog_le_exp_neg_one_mul {x : ℝ} (hx : 0 ≤ x) : log⁺ x ≤ exp (-1) * x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  refine max_le (by positivity) ?_
  have h := mul_exp_neg_le_exp_neg_one (log x)
  rwa [exp_neg, exp_log hx, ← div_eq_mul_inv, div_le_iff₀ hx] at h

/-- The positive part of the logarithm is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_posLog : LipschitzWith 1 log⁺ := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq, dist_eq, ← posLog_abs x, ← posLog_abs y,
    posLog_eq_log_max_one (abs_nonneg x), posLog_eq_log_max_one (abs_nonneg y)]
  have hmax : |max 1 (|x|) - max 1 (|y|)| ≤ |x - y| := by
    rw [max_comm 1 |x|, max_comm 1 |y|]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_abs_sub_abs_le _ _)
  exact (abs_log_sub_log_le (le_max_left _ _) (le_max_left _ _)).trans hmax

/-- The function `(x, y) ↦ x * (1 + log⁺ (y / x))` is nondecreasing in both variables on
`[0, ∞)`. At `x = 0` it is `0`. -/
theorem mul_one_add_posLog_div_mono {x x' y y' : ℝ} (hx : 0 ≤ x) (hxx' : x ≤ x') (hy : 0 ≤ y)
    (hyy' : y ≤ y') : x * (1 + log⁺ (y / x)) ≤ x' * (1 + log⁺ (y' / x')) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul]
    exact mul_nonneg hxx' (add_nonneg zero_le_one posLog_nonneg)
  have hx' : 0 < x' := hx.trans_le hxx'
  -- Replacing `x` by `x'` inside the logarithm costs `log (x' / x) ≤ x' / x - 1`.
  have hlog : log⁺ (y / x) ≤ log⁺ (y' / x') + (x' / x - 1) := calc
    log⁺ (y / x) ≤ log⁺ (y' / x' * (x' / x)) := by
      refine posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) ?_
      rw [div_mul_div_cancel₀ hx'.ne']
      gcongr
    _ ≤ log⁺ (y' / x') + log⁺ (x' / x) := posLog_mul
    _ ≤ _ := by
      rw [posLog_eq_log (((one_le_div hx).2 hxx').trans (le_abs_self _))]
      gcongr
      exact log_le_sub_one_of_pos (by positivity)
  calc x * (1 + log⁺ (y / x)) ≤ x * (1 + (log⁺ (y' / x') + (x' / x - 1))) := by gcongr
    _ = x * log⁺ (y' / x') + x' := by field
    _ ≤ x' * log⁺ (y' / x') + x' := by gcongr; exact posLog_nonneg
    _ = x' * (1 + log⁺ (y' / x')) := by ring

/-- Removing the denominator from the logarithm in `x * (1 + log⁺ (y / x))` costs at most `1`,
since `x * log⁺ x⁻¹ ≤ 1`. -/
theorem mul_one_add_posLog_div_le_one_add {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    x * (1 + log⁺ (y / x)) ≤ 1 + x * (1 + log⁺ y) := by
  have hinv : x * log⁺ x⁻¹ ≤ 1 := calc
    x * log⁺ x⁻¹ ≤ x * |x⁻¹| := by gcongr; exact posLog_le_abs _
    _ = x * x⁻¹ := by rw [abs_of_nonneg (inv_nonneg.2 hx)]
    _ ≤ 1 := mul_inv_le_one
  have hmul : x * log⁺ (y / x) ≤ x * (log⁺ y + log⁺ x⁻¹) := by
    rw [div_eq_mul_inv]
    gcongr
    exact posLog_mul
  linarith

end Real

namespace Complex

/-- Off the unit circle, `-log ‖1 - w‖` is at most the logarithmic singularity
`log⁺ (1 / |1 - ‖w‖|)` of the modulus. The hypothesis is needed: for `w = exp (θ * I)` with
small `θ ≠ 0` the right side is the junk value `log⁺ (1 / 0) = 0`, while `‖1 - w‖ < 1`. -/
theorem neg_log_norm_one_sub_le_posLog_one_div_abs_one_sub_norm {w : ℂ} (hw : ‖w‖ ≠ 1) :
    -Real.log ‖1 - w‖ ≤ Real.posLog (1 / |1 - ‖w‖|) := by
  have h0 : 0 < |1 - ‖w‖| := abs_pos.mpr (sub_ne_zero.mpr hw.symm)
  have hle : |1 - ‖w‖| ≤ ‖1 - w‖ := by simpa using abs_norm_sub_norm_le (1 : ℂ) w
  calc
    -Real.log ‖1 - w‖ ≤ -Real.log |1 - ‖w‖| := neg_le_neg (Real.log_le_log h0 hle)
    _ = Real.log (1 / |1 - ‖w‖|) := by rw [one_div, Real.log_inv]
    _ ≤ Real.posLog (1 / |1 - ‖w‖|) := le_max_right _ _

end Complex
