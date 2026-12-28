/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Weights with different exponential rates at the two ends

A holomorphic function on the strip which grows like `exp (α s)` at `-∞` and like `exp (β s)` at `∞`
is compared to a smooth weight. The exponent is `TauCeti.StripSobolev.cornerExponent α β`, which is
`α s` for `s ≤ 0` and `β s` for `s ≥ 0`, and `TauCeti.StripSobolev.cornerWeight α β` is a smooth
function at bounded distance from it whose derivative `TauCeti.StripSobolev.cornerRate α β` runs
from `α` to `β`.

## Main definitions

* `TauCeti.StripSobolev.cornerExponent`, `TauCeti.StripSobolev.cornerWeight`,
  `TauCeti.StripSobolev.cornerRate`: the exponent, its smoothing and the derivative of that.

## Main results

* `TauCeti.StripSobolev.abs_cornerWeight_sub_cornerExponent_le`: the weight is at bounded distance
  from the exponent.
* `TauCeti.StripSobolev.hasDerivAt_cornerWeight`, `TauCeti.StripSobolev.tendsto_cornerRate_atBot`,
  `TauCeti.StripSobolev.tendsto_cornerRate_atTop`: the derivative of the weight runs from `α`
  to `β`.
* `TauCeti.StripSobolev.memLp_exp_cornerWeight`: for `α > 0 > β` the exponential of the weight is
  in `Lᵖ` for every `p ≠ 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

variable {α β : ℝ}

/-- The exponent which is `α s` for `s ≤ 0` and `β s` for `s ≥ 0`. -/
def cornerExponent (α β s : ℝ) : ℝ := α * min s 0 + β * max s 0

/-- `cornerExponent α β s` is `α * min s 0 + β * max s 0`. -/
theorem cornerExponent_def (α β s : ℝ) :
    cornerExponent α β s = α * min s 0 + β * max s 0 := (rfl)

/-- On the negative half-line the exponent is `α s`. -/
theorem cornerExponent_of_nonpos {s : ℝ} (hs : s ≤ 0) : cornerExponent α β s = α * s := by
  simp [cornerExponent_def, hs]

/-- On the positive half-line the exponent is `β s`. -/
theorem cornerExponent_of_nonneg {s : ℝ} (hs : 0 ≤ s) : cornerExponent α β s = β * s := by
  simp [cornerExponent_def, hs]

/-- For `β ≤ α` the exponent is the smaller of `α s` and `β s`. -/
theorem cornerExponent_eq_min (h : β ≤ α) (s : ℝ) :
    cornerExponent α β s = min (α * s) (β * s) := by
  rcases le_total s 0 with hs | hs
  · rw [cornerExponent_of_nonpos hs, min_eq_left (mul_le_mul_of_nonpos_right h hs)]
  · rw [cornerExponent_of_nonneg hs, min_eq_right (mul_le_mul_of_nonneg_right h hs)]

/-- The exponent in terms of `|s|`. -/
theorem cornerExponent_eq_add_abs (α β s : ℝ) :
    cornerExponent α β s = (α + β) / 2 * s + (β - α) / 2 * |s| := by
  rcases le_total s 0 with hs | hs
  · rw [cornerExponent_of_nonpos hs, abs_of_nonpos hs]
    ring
  · rw [cornerExponent_of_nonneg hs, abs_of_nonneg hs]
    ring

/-- The exponent is continuous. -/
@[fun_prop]
theorem continuous_cornerExponent : Continuous (cornerExponent α β) := by
  rw [funext (cornerExponent_def α β)]
  fun_prop

/-- The exponent is Lipschitz with constant `|α| + |β|`. -/
theorem abs_cornerExponent_sub_le (α β a b : ℝ) :
    |cornerExponent α β a - cornerExponent α β b| ≤ (|α| + |β|) * |a - b| := by
  have h : cornerExponent α β a - cornerExponent α β b =
      α * (min a 0 - min b 0) + β * (max a 0 - max b 0) := by
    rw [cornerExponent_def, cornerExponent_def]
    ring
  rw [h, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  · simpa using abs_min_sub_min_le_max a 0 b 0
  · exact abs_max_sub_max_le_abs a b 0

/-- A smooth function at bounded distance from `cornerExponent α β`. -/
def cornerWeight (α β s : ℝ) : ℝ := (α + β) / 2 * s + (β - α) / 2 * log (cosh s)

/-- `cornerWeight α β s` is `(α + β) / 2 * s + (β - α) / 2 * log (cosh s)`. -/
theorem cornerWeight_def (α β s : ℝ) :
    cornerWeight α β s = (α + β) / 2 * s + (β - α) / 2 * log (cosh s) := (rfl)

/-- The derivative of `cornerWeight α β`, which runs from `α` to `β`. -/
def cornerRate (α β s : ℝ) : ℝ := (α + β) / 2 + (β - α) / 2 * tanh s

/-- `cornerRate α β s` is `(α + β) / 2 + (β - α) / 2 * tanh s`. -/
theorem cornerRate_def (α β s : ℝ) : cornerRate α β s = (α + β) / 2 + (β - α) / 2 * tanh s :=
  (rfl)

/-- The weight is smooth. -/
@[fun_prop]
theorem contDiff_cornerWeight {n : WithTop ℕ∞} : ContDiff ℝ n (cornerWeight α β) :=
  (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (contDiff_cosh.log fun s ↦ (cosh_pos s).ne'))

/-- `cornerRate α β` is the derivative of `cornerWeight α β`. -/
theorem hasDerivAt_cornerWeight (s : ℝ) :
    HasDerivAt (cornerWeight α β) (cornerRate α β s) s := by
  have h := ((hasDerivAt_id s).const_mul ((α + β) / 2)).add
    ((hasDerivAt_log_cosh s).const_mul ((β - α) / 2))
  rwa [mul_one] at h

/-- The derivative of the weight is continuous. -/
@[fun_prop]
theorem continuous_cornerRate : Continuous (cornerRate α β) :=
  continuous_const.add (continuous_const.mul continuous_tanh)

/-- The derivative of the weight tends to `α` at `-∞`. -/
theorem tendsto_cornerRate_atBot : Tendsto (cornerRate α β) atBot (𝓝 α) := by
  have h := (tendsto_tanh_atBot.const_mul ((β - α) / 2)).const_add ((α + β) / 2)
  rwa [show (α + β) / 2 + (β - α) / 2 * -1 = α by ring] at h

/-- The derivative of the weight tends to `β` at `∞`. -/
theorem tendsto_cornerRate_atTop : Tendsto (cornerRate α β) atTop (𝓝 β) := by
  have h := (tendsto_tanh_atTop.const_mul ((β - α) / 2)).const_add ((α + β) / 2)
  rwa [show (α + β) / 2 + (β - α) / 2 * 1 = β by ring] at h

/-- The derivative of the weight is bounded. -/
theorem exists_forall_norm_cornerRate_le (α β : ℝ) : ∃ K, ∀ s, ‖cornerRate α β s‖ ≤ K :=
  continuous_cornerRate.exists_forall_norm_le_of_tendsto tendsto_cornerRate_atBot
    tendsto_cornerRate_atTop

/-- The weight is at distance at most `|β - α| / 2 * log 2` from the exponent. -/
theorem abs_cornerWeight_sub_cornerExponent_le (α β s : ℝ) :
    |cornerWeight α β s - cornerExponent α β s| ≤ |β - α| / 2 * log 2 := by
  have h : cornerWeight α β s - cornerExponent α β s =
      (β - α) / 2 * (log (cosh s) - |s|) := by
    rw [cornerExponent_eq_add_abs, cornerWeight]
    ring
  rw [h, abs_mul, abs_div, abs_two]
  gcongr
  exact abs_le.2 ⟨by linarith [abs_sub_log_two_le_log_cosh s],
    by linarith [log_cosh_le_abs s, log_nonneg one_le_two]⟩

/-- For `α > 0 > β` the exponential of the weight decays at both ends, so it is in `Lᵖ`
for every `p ≠ 0`. -/
theorem memLp_exp_cornerWeight (hα : 0 < α) (hβ : β < 0) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (fun s ↦ rexp (cornerWeight α β s)) p := by
  refine ((memLp_exp_neg_mul_abs (lt_min hα (neg_pos.2 hβ)) p hp).const_mul
    (rexp (|β - α| / 2 * log 2))).of_le
    (contDiff_cornerWeight (n := 0)).continuous.rexp.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le,
    norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
  have hle : cornerExponent α β s ≤ -(min α (-β) * |s|) := by
    rcases le_total s 0 with hs | hs
    · rw [cornerExponent_of_nonpos hs, abs_of_nonpos hs, mul_neg, neg_neg]
      exact mul_le_mul_of_nonpos_right (min_le_left _ _) hs
    · rw [cornerExponent_of_nonneg hs, abs_of_nonneg hs]
      linarith [mul_le_mul_of_nonneg_right (min_le_right α (-β)) hs]
  linarith [(abs_le.1 (abs_cornerWeight_sub_cornerExponent_le α β s)).2]

end TauCeti.StripSobolev
