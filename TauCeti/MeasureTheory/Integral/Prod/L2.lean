/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Partial integrals of square-integrable functions

Integrating one coordinate against a finite measure preserves square integrability in the other.
-/

public section

namespace MeasureTheory

/-- Integrating one coordinate of an `L²` real function against a finite measure gives an
`L²` function of the other coordinate. -/
theorem MemLp.integral_prod_right_two {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν]
    {f : α × β → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (fun x ↦ ∫ y, f (x, y) ∂ν) 2 μ := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable.integral_prod_right').2
  apply (hf.integrable_sq.integral_prod_left.const_mul (ν.real Set.univ)).mono'
  · exact (hf.aestronglyMeasurable.integral_prod_right'.aemeasurable.pow_const 2)
      |>.aestronglyMeasurable
  · filter_upwards [hf.ae_memLp_prod_right] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    simpa using TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (fun y ↦ f (x, y)) Set.univ (measure_ne_top ν _) hx.integrable_sq.integrableOn

end MeasureTheory
