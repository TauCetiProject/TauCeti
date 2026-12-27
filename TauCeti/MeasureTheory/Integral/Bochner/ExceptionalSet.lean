/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Expectations bounded outside an exceptional set

Under a probability measure, a nonnegative real function that is at most `u + v` almost surely,
and at most `u` almost surely outside a set `E`, has expectation at most `u + v P(E)`
(`TauCeti.integral_le_add_mul_measureReal`). The set `E` need not be measurable: the bound is
proved on a measurable hull of `E`.
-/

public section

open MeasureTheory

namespace TauCeti

/-- **Expectation bound outside an exceptional set.** Under a probability measure, if
`0 ≤ f ≤ u + v` almost surely and `f ≤ u` almost surely outside a set `E`, then
`∫ f ≤ u + v P(E)`. The set `E` need not be measurable. -/
theorem integral_le_add_mul_measureReal {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {u v : ℝ} {E : Set Ω} (hf₀ : 0 ≤ᵐ[μ] f)
    (hf : ∀ᵐ ω ∂μ, f ω ≤ u + v) (hE : ∀ᵐ ω ∂μ, ω ∉ E → f ω ≤ u) :
    ∫ ω, f ω ∂μ ≤ u + v * μ.real E := by
  set B := toMeasurable μ E
  have hB : MeasurableSet B := measurableSet_toMeasurable μ E
  have hint : Integrable (fun ω ↦ u + B.indicator (fun _ ↦ v) ω) μ :=
    (integrable_const _).add ((integrable_const _).indicator hB)
  have hle : ∀ᵐ ω ∂μ, f ω ≤ u + B.indicator (fun _ ↦ v) ω := by
    filter_upwards [hf, hE] with ω hω hωE
    by_cases hωB : ω ∈ B
    · rwa [Set.indicator_of_mem hωB]
    · rw [Set.indicator_of_notMem hωB, add_zero]
      exact hωE fun hω ↦ hωB (subset_toMeasurable μ E hω)
  calc ∫ ω, f ω ∂μ
      ≤ ∫ ω, (u + B.indicator (fun _ ↦ v) ω) ∂μ := integral_mono_of_nonneg hf₀ hint hle
    _ = u + v * μ.real E := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hB),
          integral_indicator_const _ hB]
        simp [B, measureReal_def, mul_comm]

end TauCeti
