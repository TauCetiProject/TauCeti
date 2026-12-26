/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Integrals of powers against an integrable field

Multiplication by successive powers of a scalar of absolute value less than
one almost everywhere sends the integral to zero.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

/-- Powers of an almost everywhere strictly contractive scalar function damp
the integral of every integrable vector field. -/
theorem tendsto_integral_pow_smul_of_abs_lt_one {X E : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : X → ℝ} (hr : AEStronglyMeasurable r μ) (hlt : ∀ᵐ x ∂μ, |r x| < 1)
    {u : X → E} (hu : Integrable u μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, r x ^ n • u x ∂μ) atTop (𝓝 0) := by
  let F := fun (n : ℕ) (x : X) ↦ r x ^ n • u x
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    filter_upwards [hlt] with x hx
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx
    simpa only [F, zero_smul] using h.smul_const (u x)
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖u x‖ := by
    filter_upwards [hlt] with x hx
    rw [show F n x = r x ^ n • u x from rfl, norm_smul, norm_pow, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hx.le)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : E)) (fun x ↦ ‖u x‖)
      (fun n ↦ (hr.pow n).smul hu.aestronglyMeasurable) hu.norm hbound hlim

end MeasureTheory
