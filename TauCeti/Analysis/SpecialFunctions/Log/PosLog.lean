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

Since `|log t| = log⁺ t + log⁺ t⁻¹`, the bound `log (1 + t) ≤ log⁺ t + log 2` gives
`log (1 + t) ≤ |log t| + log 2`, which controls a logarithmic moment by a two-sided logarithm.

## Main results

* `Real.posLog_le_exp_neg_one_mul`: `log⁺ x ≤ exp (-1) * x` for `0 ≤ x`.
* `Real.lipschitzWith_posLog`: `|log⁺ x - log⁺ y| ≤ |x - y|`.
* `Real.lipschitzWith_posLog_norm` and `Real.abs_posLog_norm_sub_posLog_norm_le`:
  `|log⁺ ‖a‖ - log⁺ ‖b‖| ≤ ‖a - b‖` in a normed group.
* `Real.mul_one_add_posLog_div_mono`: `x * (1 + log⁺ (y / x)) ≤ x' * (1 + log⁺ (y' / x'))` for
  `0 ≤ x ≤ x'` and `0 ≤ y ≤ y'`.
* `Real.mul_one_add_posLog_div_le_one_add`: `x * (1 + log⁺ (y / x)) ≤ 1 + x * (1 + log⁺ y)` for
  `0 ≤ x`.
* `Real.mul_one_add_posLog_inv_nonneg`, `Real.mul_one_add_posLog_inv_of_le_one`,
  `Real.continuousOn_mul_one_add_posLog_inv`, `Real.monotoneOn_mul_one_add_posLog_inv` and
  `Real.mul_one_add_posLog_inv_le`: the log-Lipschitz modulus `r * (1 + log⁺ r⁻¹)` is nonnegative
  on `[0, ∞)`, it is `r * (1 - log r)` on `[0, 1]`, it is continuous and nondecreasing on
  `[0, ∞)`, and it lies below the affine function `(1 - log ε) * (r + ε)` for every
  `ε ∈ (0, 1]`. In particular it tends to `0` at `0⁺`
  (`Real.tendsto_mul_one_add_posLog_inv_nhdsGE_zero`).
* `Real.mul_one_add_posLog_inv_le_three_mul_sqrt`: on `[0, 1]` the log-Lipschitz modulus is at
  most `3 √r`.
* `Real.log_one_add_le_abs_log_add_log_two`: `log (1 + t) ≤ |log t| + log 2`.
* `Real.abs_log_inv_mul_sum_le`: `|log ((1/#s) ∑_{i ∈ s} x i)| ≤ ∑_{i ∈ s} |log (x i)| + log #s`
  for nonnegative `x i`.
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

/-- The function `a ↦ log⁺ ‖a‖` on a normed group is `1`-Lipschitz. -/
theorem lipschitzWith_posLog_norm {E : Type*} [SeminormedAddCommGroup E] :
    LipschitzWith 1 fun a : E ↦ log⁺ ‖a‖ := by
  simpa [Function.comp_def] using lipschitzWith_posLog.comp lipschitzWith_one_norm

/-- `|log⁺ ‖a‖ - log⁺ ‖b‖| ≤ ‖a - b‖` in a normed group. -/
theorem abs_posLog_norm_sub_posLog_norm_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    |log⁺ ‖a‖ - log⁺ ‖b‖| ≤ ‖a - b‖ := by
  simpa using lipschitzWith_posLog_norm.norm_sub_le a b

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

/-- The log-Lipschitz modulus `r * (1 + log⁺ r⁻¹)` is nonnegative on `[0, ∞)`. -/
theorem mul_one_add_posLog_inv_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ r * (1 + log⁺ r⁻¹) :=
  mul_nonneg hr (add_nonneg zero_le_one posLog_nonneg)

/-- On `[0, 1]` the log-Lipschitz modulus `r * (1 + log⁺ r⁻¹)` is `r * (1 - log r)`. -/
theorem mul_one_add_posLog_inv_of_le_one {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    r * (1 + log⁺ r⁻¹) = r * (1 - log r) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rw [posLog_eq_log (by rw [abs_inv, abs_of_pos hr]; exact (one_le_inv₀ hr).2 hr₁), log_inv,
    sub_eq_add_neg]

/-- On `[0, 1]` the log-Lipschitz modulus `r * (1 + log⁺ r⁻¹)` is at most `3 √r`. -/
theorem mul_one_add_posLog_inv_le_three_mul_sqrt {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    r * (1 + log⁺ r⁻¹) ≤ 3 * √r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ r = s * s :=
    ⟨√r, sqrt_pos.2 hpos, (mul_self_sqrt hr).symm⟩
  rw [sqrt_mul_self hs.le]
  have hs1 : s ≤ 1 := by nlinarith
  -- `log (s²)⁻¹ = 2 log s⁻¹ ≤ 2 s⁻¹`.
  have hlog : log⁺ (s * s)⁻¹ ≤ 2 * s⁻¹ := by
    refine max_le (by positivity) ?_
    rw [mul_inv, log_mul (by positivity) (by positivity)]
    have := log_le_sub_one_of_pos (inv_pos.2 hs)
    linarith
  calc s * s * (1 + log⁺ (s * s)⁻¹) ≤ s * s * (1 + 2 * s⁻¹) := by gcongr
    _ = s * s + 2 * s := by
        rw [mul_add, mul_one, show s * s * (2 * s⁻¹) = 2 * s by field_simp]
    _ ≤ 3 * s := by nlinarith

/-- The log-Lipschitz modulus `r * (1 + log⁺ r⁻¹)` is continuous on `[0, ∞)`, where it equals
`r + max 0 (negMulLog r)`. -/
theorem continuousOn_mul_one_add_posLog_inv :
    ContinuousOn (fun r : ℝ ↦ r * (1 + log⁺ r⁻¹)) (Set.Ici 0) := by
  have h : Continuous fun r : ℝ ↦ r + max 0 (negMulLog r) := by fun_prop
  refine h.continuousOn.congr fun r (hr : 0 ≤ r) ↦ ?_
  simp only [posLog_apply, log_inv, mul_add, mul_one, mul_max_of_nonneg _ _ hr, mul_zero,
    negMulLog_eq_neg, mul_neg]

/-- The log-Lipschitz modulus `r * (1 + log⁺ r⁻¹)` tends to `0` as `r → 0⁺`. -/
theorem tendsto_mul_one_add_posLog_inv_nhdsGE_zero :
    Filter.Tendsto (fun r : ℝ ↦ r * (1 + log⁺ r⁻¹)) (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
  simpa using (continuousOn_mul_one_add_posLog_inv 0 Set.self_mem_Ici).tendsto

/-- The log-Lipschitz modulus `r * (1 + log⁺ r⁻¹)` is nondecreasing on `[0, ∞)`: it is the case
`y = 1` of `Real.mul_one_add_posLog_div_mono`. -/
theorem monotoneOn_mul_one_add_posLog_inv :
    MonotoneOn (fun r : ℝ ↦ r * (1 + log⁺ r⁻¹)) (Set.Ici 0) := fun x hx _ _ hxy ↦ by
  simpa only [one_div] using mul_one_add_posLog_div_mono hx hxy zero_le_one le_rfl

/-- The log-Lipschitz modulus `r * (1 + log⁺ r⁻¹)` lies below the affine function
`(1 - log ε) * (r + ε)` for every `ε ∈ (0, 1]`. Choosing `ε = min D 1` for the weighted
integral `D` of `r` gives a substitute for Jensen's inequality, although the modulus is not
concave on `[0, ∞)`. -/
theorem mul_one_add_posLog_inv_le {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    r * (1 + log⁺ r⁻¹) ≤ (1 - log ε) * (r + ε) := by
  have hlε : 0 ≤ -log ε := neg_nonneg.2 (log_nonpos hε.le hε₁)
  rcases le_or_gt ε r with h | h
  · have hlog : log⁺ r⁻¹ ≤ -log ε := by
      rw [posLog_apply, log_inv]
      exact max_le hlε (neg_le_neg (log_le_log hε h))
    nlinarith [mul_le_mul_of_nonneg_left hlog hr]
  · rw [mul_one_add_posLog_inv_of_le_one hr (h.le.trans hε₁)]
    have hmono := monotoneOn_mul_one_sub_log ⟨hr, h.le.trans hε₁⟩ ⟨hε.le, hε₁⟩ h.le
    simp only at hmono
    nlinarith

/-- `log (1 + t)` exceeds `|log t|` by at most `log 2`. -/
theorem log_one_add_le_abs_log_add_log_two (t : ℝ) : log (1 + t) ≤ |log t| + log 2 := by
  have := posLog_nonneg (x := t⁻¹)
  rw [abs_log_eq_posLog_add_posLog_inv]
  linarith [log_one_add_le_posLog (x := t)]

open Finset in
/-- The logarithm of the average of nonnegative reals `x i` over a finite set `s` is at most
`∑_{i ∈ s} |log (x i)| + log #s` in absolute value. -/
theorem abs_log_inv_mul_sum_le {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    |log ((#s : ℝ)⁻¹ * ∑ i ∈ s, x i)| ≤ ∑ i ∈ s, |log (x i)| + log #s := by
  rcases (sum_nonneg hx).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, log_zero, abs_zero]
    exact add_nonneg (sum_nonneg fun i _ ↦ abs_nonneg _) (log_natCast_nonneg _)
  obtain ⟨j, hj, hxj⟩ := (sum_pos_iff_of_nonneg hx).1 hpos
  have hk : (1 : ℝ) ≤ #s := Nat.one_le_cast.2 (card_pos.2 ⟨j, hj⟩)
  refine abs_le.2 ⟨?_, ?_⟩
  · -- The average is at least `x j / #s`.
    have : log (x j) - log #s ≤ log ((#s : ℝ)⁻¹ * ∑ i ∈ s, x i) := by
      rw [← log_div hxj.ne' (by positivity), div_eq_inv_mul]
      exact log_le_log (by positivity) (by gcongr; exact single_le_sum hx hj)
    linarith [neg_abs_le (log (x j)),
      single_le_sum (f := fun i ↦ |log (x i)|) (fun i _ ↦ abs_nonneg _) hj]
  · -- The average is at most the sum, whose positive logarithm `Real.posLog_sum` bounds.
    calc log ((#s : ℝ)⁻¹ * ∑ i ∈ s, x i)
        ≤ log⁺ (∑ i ∈ s, x i) := (log_le_log (by positivity)
          (mul_le_of_le_one_left hpos.le (inv_le_one_of_one_le₀ hk))).trans (le_max_right 0 _)
      _ ≤ log #s + ∑ i ∈ s, log⁺ (x i) := posLog_sum _ _
      _ ≤ ∑ i ∈ s, |log (x i)| + log #s := by
        rw [add_comm]
        gcongr with i
        exact max_le (abs_nonneg _) (le_abs_self _)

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
