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
states this for normed additive commutative groups only.

On a probability space, a function whose values almost everywhere have norm `c` has `Lᵖ`
seminorm `c` for every `p ≠ 0` (`MeasureTheory.eLpNorm_eq_ofReal_of_ae_norm_eq`).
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

/-- On a probability space, a function whose values almost everywhere have norm `c` has `Lᵖ`
seminorm `c` for every `p ≠ 0`, like the constant function `c`. -/
theorem eLpNorm_eq_ofReal_of_ae_norm_eq [IsProbabilityMeasure μ] {f : α → E}
    (hf : AEStronglyMeasurable f μ) {c : ℝ} (h : ∀ᵐ x ∂μ, ‖f x‖ = c) (hp : p ≠ 0) :
    eLpNorm f p μ = ENNReal.ofReal c := by
  obtain ⟨x, hx⟩ := h.exists
  have hc : 0 ≤ c := hx ▸ norm_nonneg _
  rw [eLpNorm_congr_eNorm_ae (g := fun _ : α => c) hf aestronglyMeasurable_const
      (h.mono fun x hx => eNorm_eq_iff_norm_eq.2 (by rw [hx, Real.norm_of_nonneg hc])),
    eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero μ)]
  simp [Real.eNorm_eq_ofReal hc]

end MeasureTheory
