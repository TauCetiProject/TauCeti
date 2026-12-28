/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Mallows' bound for Opial's inequality

For an absolutely continuous function vanishing at the left endpoint, the integral of
the absolute derivative majorizes the absolute value of the function. Integrating this
estimate against the absolute derivative gives
`AbsolutelyContinuousOnInterval.lintegral_eNorm_mul_deriv_le`.

See D. S. Mitrinović, *Analytic Inequalities*, §2.23.2, Mallows' proof, p. 155.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace AbsolutelyContinuousOnInterval

variable {f : ℝ → ℝ} {a b : ℝ}

/-- If `f` is absolutely continuous on `[a, b]` and `f a = 0`, then
`|f x * f' x| ≤ (∫ₐˣ |f'|) * |f' x|` for every `x ∈ [a, b]`. -/
theorem eNorm_mul_deriv_le_of_eq_zero (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖f x * deriv f x‖ₑ ≤ ENNReal.ofReal ((∫ t in a..x, |deriv f t|) * |deriv f x|) := by
  rw [Real.eNorm_eq_ofReal_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (abs_le_integral_abs_deriv_of_eq_zero hf hfa hx) (abs_nonneg _))

/-- **Mallows' bound.** If `f` is absolutely continuous on `[a, b]` and `f a = 0`, then
`∫ₐᵇ |f f'| ≤ (∫ₐᵇ |f'|)² / 2`, the left side being a lower integral over `(a, b]`. -/
theorem lintegral_eNorm_mul_deriv_le (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) :
    ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ ≤
      ENNReal.ofReal ((∫ t in a..b, |deriv f t|) ^ 2 / 2) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Ioc_eq_empty (not_lt.2 hab.le)]
  exact (setLIntegral_mono' measurableSet_Ioc fun _ hx ↦
    eNorm_mul_deriv_le_of_eq_zero hf hfa (Ioc_subset_Icc_self hx)).trans_eq
      (hf.intervalIntegrable_deriv.abs.lintegral_ofReal_integral_mul_eq hab
        (Eventually.of_forall fun _ ↦ abs_nonneg _))

end AbsolutelyContinuousOnInterval
