/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Consequences of a nonzero integral of the squared norm

A Bochner integral is zero unless its integrand is integrable. So a function `f` whose squared
norm has nonzero integral is square integrable once it is almost everywhere strongly measurable
(`MeasureTheory.memLp_two_of_integral_norm_sq_ne_zero`), and it is not almost everywhere zero, so
its `Lᵖ` seminorm is nonzero at every positive exponent
(`MeasureTheory.eLpNorm_ne_zero_of_integral_norm_sq_ne_zero`).

For the identity function this is the case of a coefficient law with nonzero second absolute
moment, such as a law normalised by `∫ z, ‖z‖ ^ 2 ∂ν = 1`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {f : α → E}

/-- An almost everywhere strongly measurable function whose squared norm has nonzero integral is
square integrable. -/
theorem memLp_two_of_integral_norm_sq_ne_zero (hf : AEStronglyMeasurable f μ)
    (h : ∫ x, ‖f x‖ ^ 2 ∂μ ≠ 0) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).2 (Integrable.of_integral_ne_zero h)

/-- A function whose squared norm has nonzero integral has a nonzero `Lᵖ` seminorm at every
positive exponent. -/
theorem eLpNorm_ne_zero_of_integral_norm_sq_ne_zero {p : ℝ≥0∞} (hp : p ≠ 0)
    (h : ∫ x, ‖f x‖ ^ 2 ∂μ ≠ 0) : eLpNorm f p μ ≠ 0 := by
  rw [Ne, eLpNorm_eq_zero_iff hp]
  intro h0
  refine h (integral_eq_zero_of_ae (h0.mono fun x hx ↦ ?_))
  simp only [Pi.zero_apply] at hx ⊢
  simp [hx]

end MeasureTheory
