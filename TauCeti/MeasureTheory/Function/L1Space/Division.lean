/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Division of integrable functions

An a.e. strongly measurable denominator with norm bounded away from zero almost surely
has an essentially bounded inverse. So dividing by it preserves integrability, and on a finite
measure the inverse itself is integrable.
-/

public section

/-- Division by an a.e. strongly measurable function whose norm is bounded away from zero almost
everywhere preserves integrability. -/
theorem MeasureTheory.Integrable.div_of_ae_le_norm {α 𝕜 : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [NormedDivisionRing 𝕜]
    {f g : α → 𝕜}
    (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.AEStronglyMeasurable g μ)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ᵐ x ∂μ, δ ≤ ‖g x‖) :
    MeasureTheory.Integrable (fun x ↦ f x / g x) μ := by
  simp only [div_eq_mul_inv]
  refine hf.mul_bdd (c := δ⁻¹) hg.inv₀ (hb.mono fun x hx ↦ ?_)
  rw [norm_inv]
  exact inv_anti₀ hδ hx

/-- On a finite measure, the inverse of an a.e. strongly measurable function whose norm is bounded
away from zero almost everywhere is integrable. -/
theorem MeasureTheory.AEStronglyMeasurable.integrable_inv_of_ae_le_norm {α 𝕜 : Type*}
    [MeasurableSpace α] {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ]
    [NormedDivisionRing 𝕜] {g : α → 𝕜} (hg : MeasureTheory.AEStronglyMeasurable g μ)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ᵐ x ∂μ, δ ≤ ‖g x‖) :
    MeasureTheory.Integrable (fun x ↦ (g x)⁻¹) μ := by
  simpa only [one_div] using
    (MeasureTheory.integrable_const (1 : 𝕜)).div_of_ae_le_norm hg hδ hb
