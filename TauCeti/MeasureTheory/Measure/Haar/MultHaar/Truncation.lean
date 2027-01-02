/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Truncation to `[1 / ρ, ρ]` in `Lᵖ(dt / t)`

A function in `Lᵖ(dt / t)`, `p < ∞`, on the positive reals is the limit in `Lᵖ(dt / t)` of its
truncations to the intervals `[1 / ρ, ρ]` as `ρ → ∞`. The measure `dt / t` is `TauCeti.multHaar`.

## Main result

* `TauCeti.tendsto_eLpNorm_indicator_Icc_inv_sub_multHaar`: `‖1_{[1/ρ, ρ]} w - w‖_p → 0`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

/-- **Truncations to `[1 / ρ, ρ]` converge in `Lᵖ(dt / t)`** as `ρ → ∞`, for `p < ∞`. -/
theorem tendsto_eLpNorm_indicator_Icc_inv_sub_multHaar {X : Type*} [NormedAddCommGroup X]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {w : ℝ → X} (hw : MemLp w p multHaar) :
    Tendsto (fun ρ : ℝ ↦ eLpNorm ((Icc ρ⁻¹ ρ).indicator w - w) p multHaar) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_indicator_sub_of_ae_eventually_mem hp hw
    (.of_forall fun _ ↦ measurableSet_Icc.nullMeasurableSet) ?_
  filter_upwards [ae_pos_multHaar] with t ht
  filter_upwards [eventually_ge_atTop t, eventually_ge_atTop t⁻¹] with ρ h₁ h₂
  exact ⟨inv_le_of_inv_le₀ ht h₂, h₁⟩

/-- In logarithmic coordinates the compact truncations of an `Lᵖ(dt / t)` function
are eventually integrable and converge in norm for finite `p ≥ 1`. -/
theorem _root_.MeasureTheory.MemLp.integrable_and_tendsto_indicator_Icc_exp_neg
    {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ℝ → X} (hw : MemLp w p multHaar) (hp : p ≠ ∞) :
    let W := fun (ρ u : ℝ) ↦ (Icc ρ⁻¹ ρ).indicator w (Real.exp (-u))
    (∀ᶠ ρ in atTop, Integrable (W ρ)) ∧
      Tendsto (fun ρ ↦ eLpNorm (W ρ - fun u ↦ w (Real.exp (-u))) p volume) atTop (𝓝 0) := by
  refine ⟨(eventually_gt_atTop 0).mono fun ρ hρ ↦ ?_, ?_⟩
  · exact measurePreserving_exp_neg.integrable_comp_of_integrable <|
      ((hw.restrict (Icc ρ⁻¹ ρ)).integrableOn_of_subset Fact.out subset_rfl
        (multHaar_Icc_lt_top (inv_pos.2 hρ) ρ).ne).integrable_indicator measurableSet_Icc
  · exact (tendsto_eLpNorm_indicator_Icc_inv_sub_multHaar hp hw).congr fun ρ ↦
      (eLpNorm_comp_exp_neg ((Icc ρ⁻¹ ρ).indicator w - w) p).symm

end TauCeti
