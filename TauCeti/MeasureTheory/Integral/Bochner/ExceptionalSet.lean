/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Expectations bounded outside an exceptional set

Under a probability measure, a nonnegative real function that is at most `u + v` almost surely,
and at most `u` almost surely outside a set `E`, has expectation at most `u + v P(E)`
(`TauCeti.integral_le_add_mul_measureReal`). The set `E` need not be measurable: the bound is
proved on a measurable hull of `E`.

For an arbitrary measure `μ`, the integral of the bounding function `x + y 1_R` itself is at most
`x μ(univ) + y μ(R)` in `ℝ≥0∞` (`TauCeti.ofReal_integral_const_add_indicator_le`).

A real function that is at most a finite sum `∑ c i 1_{S i}` almost everywhere, with `c i ≥ 0` and
sets `S i` of finite measure, has integral at most `∑ c i μ(S i)`
(`TauCeti.integral_le_sum_mul_measureReal`). Neither the function nor the sets need be measurable.
-/

public section

open MeasureTheory Set
open scoped ENNReal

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

/-- The integral of `x + y 1_R` is at most `x μ(univ) + y μ(R)`, as an inequality in `ℝ≥0∞`. Nothing
is assumed on the measure, on the measurability of `R`, or on the signs of `x` and `y`. -/
theorem ofReal_integral_const_add_indicator_le {Ω : Type*} {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (R : Set Ω) (x y : ℝ) :
    ENNReal.ofReal (∫ ω, x + R.indicator (fun _ ↦ y) ω ∂μ) ≤
      ENNReal.ofReal x * μ univ + ENNReal.ofReal y * μ R := by
  calc ENNReal.ofReal (∫ ω, x + R.indicator (fun _ ↦ y) ω ∂μ)
    _ ≤ ∫⁻ ω, ENNReal.ofReal (x + R.indicator (fun _ ↦ y) ω) ∂μ :=
        TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
    _ ≤ ∫⁻ ω, ENNReal.ofReal x + R.indicator (fun _ ↦ ENNReal.ofReal y) ω ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ R <;> simp [hω, ENNReal.ofReal_add_le]
    _ ≤ ENNReal.ofReal x * μ univ + ENNReal.ofReal y * μ R := by
        rw [lintegral_add_left measurable_const, lintegral_const]
        gcongr
        exact lintegral_indicator_const_le R _

/-- If `f ≤ ∑ i ∈ s, c i 1_{S i}` almost everywhere, with `c i ≥ 0` and sets `S i` of finite
measure, then `∫ f ≤ ∑ i ∈ s, c i μ(S i)`. Neither `f` nor the sets `S i` need be measurable. -/
theorem integral_le_sum_mul_measureReal {ι Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {s : Finset ι} {c : ι → ℝ} {S : ι → Set Ω} {f : Ω → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hS : ∀ i ∈ s, μ (S i) ≠ ∞) (hf : ∀ᵐ ω ∂μ, f ω ≤ ∑ i ∈ s, (S i).indicator (fun _ ↦ c i) ω) :
    ∫ ω, f ω ∂μ ≤ ∑ i ∈ s, c i * μ.real (S i) := by
  by_cases hfi : Integrable f μ
  swap
  · rw [integral_undef hfi]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc i hi) measureReal_nonneg
  -- Replace each `S i` by a measurable hull, which has the same measure.
  have hint : ∀ i ∈ s, Integrable ((toMeasurable μ (S i)).indicator fun _ ↦ c i) μ := fun i hi ↦
    (integrable_indicator_iff (measurableSet_toMeasurable _ _)).2
      (integrableOn_const (by simpa using hS i hi))
  calc ∫ ω, f ω ∂μ
    _ ≤ ∫ ω, ∑ i ∈ s, (toMeasurable μ (S i)).indicator (fun _ ↦ c i) ω ∂μ := by
        refine integral_mono_ae hfi (integrable_finsetSum _ hint) (hf.mono fun ω hω ↦ hω.trans ?_)
        exact Finset.sum_le_sum fun i hi ↦
          indicator_le_indicator_of_subset (subset_toMeasurable μ (S i)) (fun _ ↦ hc i hi) ω
    _ = ∑ i ∈ s, c i * μ.real (S i) := by
        rw [integral_finsetSum _ hint]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_indicator_const _ (measurableSet_toMeasurable _ _), measureReal_def,
          measure_toMeasurable, ← measureReal_def, smul_eq_mul, mul_comm]

end TauCeti
