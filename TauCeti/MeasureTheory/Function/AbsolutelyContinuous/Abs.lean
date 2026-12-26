/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The absolute value as an absolutely continuous function

The function `|x|` is absolutely continuous on every interval, and its derivative is almost
everywhere the sign function, which has bounded variation. So `|x|` is an example for estimates that
assume a first derivative of bounded variation.

## Main results

* `TauCeti.absolutelyContinuousOnInterval_abs`: `|x|` is absolutely continuous on every interval.
* `TauCeti.derivWithin_abs_ae`: its derivative within `[a, b]` is the sign of `x` for almost every
  `x ∈ [a, b]`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- `|x|` is absolutely continuous on every interval. -/
theorem absolutelyContinuousOnInterval_abs (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x : ℝ ↦ |x|) a b :=
  (lipschitzWith_one_norm (E := ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.congr
    fun x _ ↦ Real.norm_eq_abs x

/-- The derivative of `|x|` within `[a, b]` is the sign of `x` for almost every `x ∈ [a, b]`. -/
theorem derivWithin_abs_ae (a b : ℝ) : ∀ᵐ x ∂volume.restrict (Icc a b),
    derivWithin (fun x : ℝ ↦ |x|) (Icc a b) x = SignType.sign x := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), deriv_abs]

end TauCeti
