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
Each truncation to an interval `[a, b]` with `0 < a` is integrable for `dt / t`.

## Main results

* `TauCeti.integrable_indicator_Icc_multHaar`: truncations to `[a, b]`, `0 < a`, are integrable.
* `TauCeti.tendsto_eLpNorm_indicator_Icc_inv_sub_multHaar`: `‖1_{[1/ρ, ρ]} w - w‖_p → 0`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

/-- For `0 < a`, the truncation to `[a, b]` of a function in `Lᵖ(dt / t)`, `1 ≤ p`, is integrable
for `dt / t`, because `[a, b]` has finite measure. -/
theorem integrable_indicator_Icc_multHaar {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {w : ℝ → X} (hw : MemLp w p multHaar) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable ((Icc a b).indicator w) multHaar := by
  have : IsFiniteMeasure (multHaar.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.2 (multHaar_Icc_lt_top ha b).ne
  have hi : IntegrableOn w (Icc a b) multHaar := (hw.restrict _).integrable hp
  exact hi.integrable_indicator measurableSet_Icc

/-- **Truncations to `[1 / ρ, ρ]` converge in `Lᵖ(dt / t)`** as `ρ → ∞`, for `p < ∞`. -/
theorem tendsto_eLpNorm_indicator_Icc_inv_sub_multHaar {X : Type*} [NormedAddCommGroup X]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {w : ℝ → X} (hw : MemLp w p multHaar) :
    Tendsto (fun ρ : ℝ ↦ eLpNorm ((Icc ρ⁻¹ ρ).indicator w - w) p multHaar) atTop (𝓝 0) := by
  have hmem : ∀ᵐ t ∂multHaar, ∀ᶠ ρ : ℝ in atTop, t ∉ (Icc ρ⁻¹ ρ)ᶜ := by
    filter_upwards [ae_pos_multHaar] with t ht
    filter_upwards [eventually_ge_atTop t, eventually_ge_atTop t⁻¹] with ρ h₁ h₂
    exact notMem_compl_iff.2 ⟨inv_le_of_inv_le₀ ht h₂, h₁⟩
  refine (tendsto_eLpNorm_restrict_of_ae_eventually_notMem hp hw
    (.of_forall fun _ : ℝ ↦ measurableSet_Icc.compl.nullMeasurableSet) hmem).congr fun ρ ↦ ?_
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.compl.nullMeasurableSet,
    indicator_compl, eLpNorm_sub_comm]

end TauCeti
