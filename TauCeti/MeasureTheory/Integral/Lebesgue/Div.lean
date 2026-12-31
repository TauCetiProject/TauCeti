/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Integrals of weighted ratios of functions with values in `[0, ∞]`

For almost everywhere measurable functions `X`, `Y` and `a` with values in `[0, ∞]`, this file
considers the integral of `Y / X * a`, with the conventions of `ℝ≥0∞` for quotients and products.
All the functions in the results below are assumed to be almost everywhere measurable, except for
the limits in Fatou's lemma.

## Main results

* `AEMeasurable.ae_eq_zero_imp_and_eq_top_imp_of_lintegral_div_mul_ne_top`: if the integral is
  finite, then almost everywhere on `{a ≠ 0}`, `Y` vanishes where `X` does, and `X` is infinite
  where `Y` is.
* `TauCeti.MeasureTheory.lintegral_div_le_liminf_lintegral_div_mul`: Fatou's lemma for the ratios
  `Y i / X i` with weights which tend to `1`, along a countably generated filter.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AEMeasurable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Let `X`, `Y` and `a` be almost everywhere measurable functions with values in `[0, ∞]`. If
`∫⁻ Y / X * a ∂μ` is finite, then at almost every point where the weight `a` does not vanish, `Y`
vanishes if `X` does, and `X` is infinite if `Y` is. -/
theorem ae_eq_zero_imp_and_eq_top_imp_of_lintegral_div_mul_ne_top {X Y a : Ω → ℝ≥0∞}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (ha : AEMeasurable a μ)
    (h : ∫⁻ ω, Y ω / X ω * a ω ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, a ω ≠ 0 → (X ω = 0 → Y ω = 0) ∧ (Y ω = ∞ → X ω = ∞) := by
  filter_upwards [ae_lt_top' ((hY.div hX).mul ha) h] with ω hω ha0
  refine ⟨fun hX0 ↦ ?_, fun hY_top ↦ ?_⟩
  · by_contra hY0
    simp [hX0, ENNReal.div_zero hY0, ENNReal.top_mul ha0] at hω
  · by_contra hX_top
    simp [hY_top, ENNReal.top_div_of_ne_top hX_top, ENNReal.top_mul ha0] at hω

end AEMeasurable

namespace TauCeti.MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Fatou's lemma for ratios.** Let `X i`, `Y i` and `a i` be almost everywhere measurable
functions with values in `[0, ∞]`, for `i` in a type with a countably generated filter `l`. If,
almost everywhere, `Y i` tends to `V`, `X i` tends to `Z` and the weights `a i` tend to `1` along
`l`, then `∫⁻ V / Z ∂μ ≤ liminf ∫⁻ Y i / X i * a i ∂μ`, where the lower limit is along `l`. -/
theorem lintegral_div_le_liminf_lintegral_div_mul {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {X Y a : ι → Ω → ℝ≥0∞} {V Z : Ω → ℝ≥0∞}
    (hY : ∀ i, AEMeasurable (Y i) μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (ha : ∀ i, AEMeasurable (a i) μ) (hY_lim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ Y i ω) l (𝓝 (V ω)))
    (hXZ : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (Z ω)))
    (ha_lim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ a i ω) l (𝓝 1)) :
    ∫⁻ ω, V ω / Z ω ∂μ ≤ liminf (fun i ↦ ∫⁻ ω, Y i ω / X i ω * a i ω ∂μ) l := by
  obtain rfl | hl := l.eq_or_neBot
  · simp
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' fun i ↦ by fun_prop)
  filter_upwards [hY_lim, hXZ, ha_lim] with ω hYω hXω haω
  have h_lim : Tendsto (fun i ↦ (X i ω)⁻¹ * a i ω) l (𝓝 (Z ω)⁻¹) := by
    simpa using ENNReal.Tendsto.mul hXω.inv (Or.inr ENNReal.one_ne_top) haω (Or.inl one_ne_zero)
  have h := ENNReal.le_liminf_mul (f := l) (u := fun i ↦ Y i ω) (v := fun i ↦ (X i ω)⁻¹ * a i ω)
  rw [hYω.liminf_eq, h_lim.liminf_eq] at h
  simpa only [Pi.mul_def, div_eq_mul_inv, mul_assoc] using h

end TauCeti.MeasureTheory
