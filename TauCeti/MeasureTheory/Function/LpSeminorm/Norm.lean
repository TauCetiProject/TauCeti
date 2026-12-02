/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The `Lᵖ` seminorm of pointwise norms

Passing from an almost everywhere strongly measurable function `f` to its pointwise norms
`x ↦ ‖f x‖` does not change the `Lᵖ` seminorm, for values in any seminormed additive group
(`MeasureTheory.eLpNorm_norm_of_seminormedAddGroup`). Mathlib's `MeasureTheory.eLpNorm_norm`
states this for normed additive commutative groups only. The pointwise norms of a function in
`L^∞` are bounded almost everywhere by its `L^∞` seminorm, as a real number
(`MeasureTheory.MemLp.ae_norm_le_toReal_eLpNorm_top`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [SeminormedAddGroup E]

/-- Passing to pointwise norms does not change the `Lᵖ` seminorm of an almost everywhere strongly
measurable function with values in a seminormed additive group. This generalizes Mathlib's
`MeasureTheory.eLpNorm_norm` from normed additive commutative groups. The measurability hypothesis
is needed because `eLpNorm` is `∞` on functions that are not almost everywhere strongly
measurable, while `x ↦ ‖f x‖` may still be. -/
@[simp]
theorem eLpNorm_norm_of_seminormedAddGroup (f : α → E) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => ‖f x‖) p μ = eLpNorm f p μ :=
  eLpNorm_congr_eNorm_ae (continuous_norm.comp_aestronglyMeasurable hf) hf
    (.of_forall fun _ => eNorm_eq_iff_norm_eq.2 (Real.norm_of_nonneg (norm_nonneg _)))

/-- The pointwise norms of a function in `L^∞` are bounded almost everywhere by its `L^∞`
seminorm, as a real number. -/
theorem MemLp.ae_norm_le_toReal_eLpNorm_top {f : α → E} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ∞ μ).toReal := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  have hne : eLpNormEssSup f μ ≠ ∞ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := f)] with x hx
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hne hx

end MeasureTheory
