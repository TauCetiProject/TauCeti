/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Intensity
import TauCeti.Probability.PointProcess.Finite.GNZ

/-!
# Campbell's formula for finite Poisson configurations

For a diffuse finite intensity on a window, the sum of a function over a Poisson configuration
is integrable exactly when the function is integrable against the intensity. Its expectation is
then the integral against the intensity. The converse integrability implication matters for
log-likelihood ratios, whose expectations can diverge even for two finite intensities.

The Mecke identity `TauCeti.lintegral_sum_erase_poissonConfigLaw` shows that the configuration has
the given intensity in the sense of `TauCeti.HasIntensity`, and Campbell's formula for random
configurations with an intensity applies.

## Main results

* `TauCeti.hasIntensity_poissonConfigLaw` and `TauCeti.hasIntensity_poissonConfigLaw_withDensity`:
  the intensity of a Poisson configuration.
* `TauCeti.integrable_sum_poissonConfigLaw_iff` and `TauCeti.integral_sum_poissonConfigLaw`:
  integrability and expectation of a sum over a Poisson configuration.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S E : Type*} [MeasurableSpace S]
  {μ : Measure S} {W : Set S} {f : S → E}

/-- Integrability of a sum over Poisson configurations implies integrability on the window,
even when the intensity has atoms. -/
theorem integrableOn_of_integrable_sum_poissonConfigLaw [TopologicalSpace E]
    [ESeminormedAddCommMonoid E] (hW : μ W ≠ ∞)
    (hf : Integrable (fun x : Finset S ↦ ∑ u ∈ x, f u) (poissonConfigLaw μ W)) :
    IntegrableOn f W μ := by
  classical
  -- The one-point term has strictly positive weight and sees the entire intensity.
  rw [poissonConfigLaw_def] at hf
  have h₁ := hf.mono_measure (Measure.le_sum _ 1)
  simp only [Nat.factorial_one, Nat.cast_one, div_one] at h₁
  rw [integrable_smul_measure (by simp [hW]) ENNReal.coe_ne_top] at h₁
  have h := h₁.comp_measurable (measurable_toConfig 1)
  refine ((measurePreserving_funUnique (μ.restrict W) (Fin 1)).integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) S).measurableEmbedding).mp ?_
  have hs (x : Fin 1 → S) : toConfig x = {x default} := by
    ext u
    simp [mem_toConfig, eq_comm]
  simp only [Function.comp_def, hs, Finset.sum_singleton, MeasurableEquiv.funUnique_apply] at h ⊢
  exact h

variable [MeasurableEq S]

/-- **The intensity of a Poisson configuration.** For a diffuse intensity `μ`, finite on the window
`W`, a configuration with the Poisson law `poissonConfigLaw μ W` has intensity `μ` on `W`. -/
theorem hasIntensity_poissonConfigLaw [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞) :
    HasIntensity (poissonConfigLaw μ W) id μ W 1 := by
  classical
  have := isProbabilityMeasure_poissonConfigLaw μ hW
  refine hasIntensity_iff.2 ⟨measurable_id, measurable_one, fun g hg ↦ ?_⟩
  simpa using lintegral_sum_erase_poissonConfigLaw μ (W := W) (g := fun u _ ↦ g u)
    fun _ ↦ hg.comp measurable_fst

/-- A Poisson configuration whose diffuse intensity has density `ρ` with respect to `μ` restricted
to `W`, with `∫_W ρ dμ < ∞`, has intensity `ρ · μ` on `W`. -/
theorem hasIntensity_poissonConfigLaw_withDensity {ρ : S → ℝ≥0∞} (hρ : Measurable ρ)
    [NullSingletonClass ((μ.restrict W).withDensity ρ)] (hfin : ∫⁻ u in W, ρ u ∂μ ≠ ∞) :
    HasIntensity (poissonConfigLaw ((μ.restrict W).withDensity ρ) Set.univ) id μ W ρ := by
  have : NullSingletonClass (((μ.restrict W).withDensity ρ).restrict Set.univ) := by
    rwa [Measure.restrict_univ]
  exact (hasIntensity_withDensity_one_iff hρ).1 <|
    hasIntensity_poissonConfigLaw (by simpa using hfin)

/-- A sum over a Poisson configuration of finite diffuse intensity is integrable exactly
when its summand is integrable against the intensity. -/
theorem integrable_sum_poissonConfigLaw_iff [TopologicalSpace E] [ESeminormedAddCommMonoid E]
    [ContinuousAdd E] [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞) :
    Integrable (fun x : Finset S ↦ ∑ u ∈ x, f u) (poissonConfigLaw μ W) ↔
      IntegrableOn f W μ :=
  ⟨integrableOn_of_integrable_sum_poissonConfigLaw hW, fun hf ↦
    (hasIntensity_poissonConfigLaw hW).integrable_sum (by simpa using hf.integrable)⟩

/-- **Campbell's formula** for the Poisson law on a window of finite diffuse intensity.
When the summand is not integrable, both Bochner integrals take the value zero. -/
theorem integral_sum_poissonConfigLaw [NullSingletonClass (μ.restrict W)] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hW : μ W ≠ ∞) (f : S → E) :
    (∫ x, ∑ u ∈ x, f u ∂poissonConfigLaw μ W) = ∫ u in W, f u ∂μ := by
  by_cases hf : IntegrableOn f W μ
  · simpa using (hasIntensity_poissonConfigLaw hW).integral_sum (by simpa using hf.integrable)
  · rw [integral_undef (mt (integrableOn_of_integrable_sum_poissonConfigLaw hW) hf),
      integral_undef hf]

end TauCeti
