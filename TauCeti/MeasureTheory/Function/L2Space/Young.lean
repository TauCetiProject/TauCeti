/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Real.Sqrt.Young
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# Young's inequality for the integral of the square of a sum

For `u` a.e. strongly measurable, `v` in `L²` and `δ > 0`,
`∫ ‖u + v‖² ≤ (1 + δ) ∫ ‖u‖² + (1 + δ⁻¹) ∫ ‖v‖²`
(`MeasureTheory.MemLp.integral_norm_add_sq_le`). In this form a perturbation `v` of `u`
changes the integral of the square by a factor close to `1`, up to a multiple of the integral for
`v`.
-/

public section

open MeasureTheory

/-- **Young's inequality for the square of a sum**: for `v` in `L²`, `u` measurable and `δ > 0`,
`∫ ‖u + v‖² ≤ (1 + δ) ∫ ‖u‖² + (1 + δ⁻¹) ∫ ‖v‖²`. If `u` is not in `L²`, then neither is `u + v`,
and the integral on the left is `0`. -/
theorem MeasureTheory.MemLp.integral_norm_add_sq_le {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] {u v : α → F} (hv : MemLp v 2 μ)
    (hu : AEStronglyMeasurable u μ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, ‖u x + v x‖ ^ 2 ∂μ ≤ (1 + δ) * (∫ x, ‖u x‖ ^ 2 ∂μ) + (1 + δ⁻¹) * ∫ x, ‖v x‖ ^ 2 ∂μ := by
  by_cases hu2 : MemLp u 2 μ
  · exact (TauCeti.sqrt_le_sqrt_add_sqrt_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).1 (hu2.sqrt_integral_norm_add_sq_le hv) δ hδ
  · rw [integral_undef fun h ↦ hu2 ?_]
    · positivity
    · simpa using ((memLp_two_iff_integrable_sq_norm (hu.add hv.aestronglyMeasurable)).2 h).sub hv
