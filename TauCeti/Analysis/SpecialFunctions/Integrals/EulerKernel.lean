/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Euler-kernel interval integrability

Interval integrability on `[0, 1]` for real Euler-type kernels
`(1 - s)^(b - 1) s^(a - 1) (x + (1 - x) s)^c` and the Euler digamma kernel
`(w ^ (a - 1) - 1) / (1 - w)`, shared between the Euler integral representation of real digamma
and the zero-balanced hypergeometric connection formula.

## Main declarations

* `TauCeti.add_one_sub_mul_pos`: positivity of the Euler-kernel denominator `x + (1 - x) * s`
  for `0 < x` and `s ∈ [0, 1]`.
* `TauCeti.intervalIntegrable_rpow_mul_add_mul_rpow`,
  `TauCeti.intervalIntegrable_one_sub_rpow_mul_rpow_mul_add_mul_rpow`, and
  `TauCeti.intervalIntegrable_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow`: interval
  integrability on `[0, 1]` of the singular and regularized Euler kernels.
* `Real.intervalIntegrable_rpow_sub_one_div_one_sub`: interval integrability of the Euler
  digamma kernel `(w ^ (a - 1) - 1) / (1 - w)` on `[0, 1]` for `0 < a`.
-/

public section

namespace TauCeti

/-- For `0 < x` and `s ∈ [0, 1]`, the Euler-kernel denominator `x + (1 - x) * s` is positive. -/
theorem add_one_sub_mul_pos {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < x + (1 - x) * s := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · simpa using hx
  · have hsum : x + (1 - x) * s = s + x * (1 - s) := by ring
    rw [hsum]
    linarith [mul_nonneg hx.le (sub_nonneg.mpr hs.2)]

private theorem continuousOn_add_one_sub_mul_rpow {x : ℝ} (hx : 0 < x) (c : ℝ) :
    ContinuousOn (fun s : ℝ ↦ (x + (1 - x) * s) ^ c) (Set.Icc 0 1) :=
  ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (add_one_sub_mul_pos hx hs).ne'

/-- Interval integrability on `[0, 1]` of the half-singular Euler kernel
`s ^ (a - 1) * (x + (1 - x) * s) ^ c` for `0 < a` and `0 < x`. -/
theorem intervalIntegrable_rpow_mul_add_mul_rpow {a x : ℝ} (ha : 0 < a) (hx₀ : 0 < x) (c : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ (a - 1) * (x + (1 - x) * s) ^ c)
      MeasureTheory.volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn <| by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_add_one_sub_mul_rpow hx₀ c

/-- Interval integrability on `[0, 1]` of the beta-weighted Euler kernel
`(1 - s) ^ (b - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ c` for `0 < a`, `0 < b`, and
`0 < x`. -/
theorem intervalIntegrable_one_sub_rpow_mul_rpow_mul_add_mul_rpow {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx₀ : 0 < x) (c : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (b - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ c)
      MeasureTheory.volume 0 1 :=
  ((intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩).mul_continuousOn <| by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_add_one_sub_mul_rpow hx₀ c).congr fun _ _ ↦ by ring

/-- Interval integrability on `[0, 1]` of the regularized Euler kernel
`((1 - s) ^ (b - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ c` for `0 < a`, `0 < b`, and
`0 < x`. -/
theorem intervalIntegrable_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx₀ : 0 < x) (c : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ ((1 - s) ^ (b - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ c)
      MeasureTheory.volume 0 1 :=
  ((intervalIntegrable_one_sub_rpow_mul_rpow_mul_add_mul_rpow ha hb hx₀ c).sub
    (intervalIntegrable_rpow_mul_add_mul_rpow ha hx₀ c)).congr fun _ _ ↦ by ring

end TauCeti

namespace Real

open Filter MeasureTheory Set

/-- For every `0 < a`, the Euler digamma kernel `(w ^ (a - 1) - 1) / (1 - w)` is interval
integrable on `[0, 1]`. -/
theorem intervalIntegrable_rpow_sub_one_div_one_sub {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun w : ℝ ↦ (w ^ (a - 1) - 1) / (1 - w)) volume 0 1 := by
  have hdom : IntervalIntegrable (fun w : ℝ ↦ w ^ (a - 1) + (⌈a⌉₊ : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).add intervalIntegrable_const
  rw [intervalIntegrable_iff, IntegrableOn, uIoc_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hdom ⊢
  refine hdom.mono' ((((ContinuousOn.rpow_const (s := Ioo (0 : ℝ) 1) continuousOn_id
    fun w hw ↦ Or.inl hw.1.ne').sub continuousOn_const).div (continuousOn_const.sub continuousOn_id)
      fun w hw ↦ sub_ne_zero.mpr hw.2.ne').aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  simpa only [Real.norm_eq_abs] using Real.abs_rpow_sub_one_div_one_sub_le ha hw.1 hw.2

end Real
