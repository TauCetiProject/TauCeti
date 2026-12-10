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
states this for normed additive commutative groups only. Similarly, the `Lᵖ` seminorm of a finite
sum of almost everywhere nonnegative real functions is that of the sum of their `ℝ≥0∞`-valued
versions (`MeasureTheory.eLpNorm_sum_ofReal`), a finite-sum form of Mathlib's
`MeasureTheory.eLpNorm_ofReal`. A function of `L^∞` is bounded almost everywhere by its norm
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

/-- **A function of `L^∞` is bounded by its norm.** If `f ∈ L^∞(μ)`, then
`‖f x‖ ≤ ‖f‖_∞` for almost every `x`, with the real-valued norm `(eLpNorm f ∞ μ).toReal`. -/
theorem MemLp.ae_norm_le_toReal_eLpNorm_top {f : α → E} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_ne_top).1
    ((ofReal_norm _).trans_le (hx.trans eLpNormEssSup_le_eLpNorm_top))

/-- The `Lᵖ` seminorm of a finite sum of almost everywhere nonnegative real functions is that of the
sum of their `ℝ≥0∞`-valued versions. This is the finite-sum form of Mathlib's
`MeasureTheory.eLpNorm_ofReal`. -/
theorem eLpNorm_sum_ofReal {ι : Type*} {s : Finset ι} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ᵐ[μ] f i) :
    eLpNorm (fun x ↦ ∑ i ∈ s, ENNReal.ofReal (f i x)) p μ =
      eLpNorm (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  have hf' : ∀ᵐ x ∂μ, ∀ i ∈ s, 0 ≤ f i x := (Filter.eventually_all_finset s).2 hf
  rw [← eLpNorm_ofReal _ (hf'.mono fun x hx ↦ Finset.sum_nonneg hx)]
  exact eLpNorm_congr_ae (hf'.mono fun x hx ↦ (ENNReal.ofReal_sum_of_nonneg hx).symm)

end MeasureTheory
