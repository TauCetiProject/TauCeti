/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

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

end TauCeti
