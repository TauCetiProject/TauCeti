/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Continuity from above of the lower integral

Reverse Fatou applied to measurable minorants gives continuity from above even when the
functions themselves are not measurable.
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory

/-- The lower integral commutes with the infimum of a decreasing sequence with finite
initial integral, without measurability assumptions. -/
theorem lintegral_iInf_of_antitone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ≥0∞} (hF : Antitone F) (hfin : ∫⁻ x, F 0 x ∂μ ≠ ∞) :
    ∫⁻ x, ⨅ n, F n x ∂μ = ⨅ n, ∫⁻ x, F n x ∂μ := by
  refine le_antisymm (le_iInf_lintegral F) ?_
  choose g hg hle heq using fun n ↦ exists_measurable_le_lintegral_eq μ (F n)
  have hanti : Antitone (fun n ↦ ∫⁻ x, F n x ∂μ) := fun _ _ h ↦ lintegral_mono (hF h)
  rw [← (tendsto_atTop_iInf hanti).limsup_eq]
  simp_rw [heq]
  refine (limsup_lintegral_le (F 0) hg
    (fun n ↦ ae_of_all _ ((hle n).trans (hF (Nat.zero_le n)))) hfin).trans ?_
  refine lintegral_mono fun x ↦ ?_
  have hx : Antitone (fun n ↦ F n x) := fun _ _ h ↦ hF h x
  rw [← (tendsto_atTop_iInf hx).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n ↦ hle n x)

end MeasureTheory
