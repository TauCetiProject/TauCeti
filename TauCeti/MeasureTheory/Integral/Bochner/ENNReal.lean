/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Bochner integrals against the real values of a `[0, ∞]`-valued function

A weight `f` with values in `[0, ∞]` pairs with real functions through its real values
`x ↦ (f x).toReal`. This file compares such Bochner integrals with lower Lebesgue integrals.

* If the product `f * g` of two weights is almost everywhere measurable and `∫⁻ f * g < ∞`, then
  `∫ f.toReal * g.toReal` is the real value of this integral
  (`MeasureTheory.integral_toReal_mul_toReal`).
* For every real function `u`, the integral `∫ f.toReal * u` is at most `∫⁻ f * u⁺`, where `u⁺` is
  the positive part (`MeasureTheory.ofReal_integral_toReal_mul_le`). This needs no measurability.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If the product of two `[0, ∞]`-valued functions is almost everywhere measurable and has finite
integral, then the real value of this integral is the Bochner integral of the product of their real
values. -/
theorem integral_toReal_mul_toReal {f g : α → ℝ≥0∞} (hm : AEMeasurable (fun x ↦ f x * g x) μ)
    (hfg : ∫⁻ x, f x * g x ∂μ ≠ ∞) :
    ∫ x, (f x).toReal * (g x).toReal ∂μ = (∫⁻ x, f x * g x ∂μ).toReal := by
  simp only [← ENNReal.toReal_mul]
  exact integral_toReal hm (ae_lt_top' hm hfg)

/-- The integral of a real function `u` against the real values of a `[0, ∞]`-valued function `f` is
at most the lower integral of the positive part of `u` against `f`. No measurability or
integrability is needed. -/
theorem ofReal_integral_toReal_mul_le (f : α → ℝ≥0∞) (u : α → ℝ) :
    ENNReal.ofReal (∫ x, (f x).toReal * u x ∂μ) ≤ ∫⁻ x, f x * ENNReal.ofReal (u x) ∂μ := by
  refine TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
    (lintegral_mono fun x ↦ ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  gcongr
  exact ENNReal.ofReal_toReal_le

end MeasureTheory
