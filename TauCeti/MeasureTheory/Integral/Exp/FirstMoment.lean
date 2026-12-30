/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# First moments of functions compared with an exponential

A function `f : ℝ → ℝ≥0∞` below an exponential `m e^{a s}`, `a > 0`, on `(-∞, 0]` has first moment
at most `m / a²` there, and a function above `m e^{a t}` on `[0, c]` has first moment on `(0, ∞)` at
least that of the exponential over `[0, c]`. The function need not be measurable, and the bounds
are only needed almost everywhere.

## Main results

* `TauCeti.lintegral_mul_ofReal_neg_le_of_le_mul_exp`: the upper bound on the left of `0`.
* `TauCeti.ofReal_le_lintegral_mul_ofReal_of_mul_exp_le`: the lower bound on the right of `0`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {f : ℝ → ℝ≥0∞} {m a : ℝ}

/-- A function bounded by `m e^{a s}` almost everywhere on `(-∞, 0]`, with `a > 0`, has first moment
at most `m / a²` on `(-∞, 0]`. -/
theorem lintegral_mul_ofReal_neg_le_of_le_mul_exp (ha : 0 < a)
    (hf : ∀ᵐ s ∂volume.restrict (Iic 0), f s ≤ ENNReal.ofReal (m * Real.exp (a * s))) :
    ∫⁻ x, f x * ENNReal.ofReal (-x) ≤ ENNReal.ofReal (m * (1 / a ^ 2)) := by
  calc ∫⁻ x, f x * ENNReal.ofReal (-x)
      ≤ ∫⁻ x, (Ioi 0).indicator (fun x ↦
          ENNReal.ofReal m * ENNReal.ofReal (x * Real.exp (-(a * x)))) (-x) := by
        refine lintegral_mono_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Iic).1 hf] with x hfx
        rcases le_or_gt 0 x with hx | hx
        · simp [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hx)]
        · rw [indicator_of_mem (show -x ∈ Ioi 0 by simpa using hx), mul_neg, neg_neg,
            mul_comm (-x), ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
            ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
          exact mul_le_mul_left (hfx hx.le) _
    _ = ENNReal.ofReal (m * (1 / a ^ 2)) := by
        rw [lintegral_neg_eq_self, lintegral_indicator measurableSet_Ioi,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_Ioi_ofReal_self_mul_exp_neg_mul ha, ← ENNReal.ofReal_mul' (by positivity)]

/-- A function bounded below by `m e^{a t}` almost everywhere on `[0, c]` has first moment on
`(0, ∞)` at least `m ((c / a - 1 / a²) e^{a c} + 1 / a²)`, the first moment of `m e^{a t}` over
`[0, c]`. For `a = 0` the bound reads `0`, by the convention `1 / 0 = 0`. -/
theorem ofReal_le_lintegral_mul_ofReal_of_mul_exp_le {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ᵐ t ∂volume.restrict (Icc 0 c), ENNReal.ofReal (m * Real.exp (a * t)) ≤ f t) :
    ENNReal.ofReal (m * ((c / a - 1 / a ^ 2) * Real.exp (a * c) + 1 / a ^ 2)) ≤
      ∫⁻ x, f x * ENNReal.ofReal x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h0 : ∀ x ∈ Icc 0 c, 0 ≤ x * Real.exp (a * x) := fun x hx ↦
    mul_nonneg hx.1 (Real.exp_pos _).le
  calc ENNReal.ofReal (m * ((c / a - 1 / a ^ 2) * Real.exp (a * c) + 1 / a ^ 2))
      = ∫⁻ x in Icc 0 c, ENNReal.ofReal (m * Real.exp (a * x)) * ENNReal.ofReal x := by
        rw [← integral_mul_exp_mul ha, intervalIntegral.integral_of_le hc,
          ← integral_Icc_eq_integral_Ioc,
          ENNReal.ofReal_mul' (setIntegral_nonneg measurableSet_Icc h0),
          ofReal_integral_eq_lintegral_ofReal
            (by fun_prop : Continuous fun x ↦ x * Real.exp (a * x)).integrableOn_Icc
            (ae_restrict_of_forall_mem measurableSet_Icc h0),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        rw [← ENNReal.ofReal_mul' (h0 x hx), ← ENNReal.ofReal_mul' hx.1]
        ring_nf
    _ ≤ ∫⁻ x in Icc 0 c, f x * ENNReal.ofReal x :=
        lintegral_mono_ae (hf.mono fun x hx ↦ mul_le_mul_left hx _)
    _ ≤ ∫⁻ x, f x * ENNReal.ofReal x := setLIntegral_le_lintegral _ _

end TauCeti
