/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Intensity
import TauCeti.Data.ENNReal.Factorial
import TauCeti.Probability.PointProcess.Finite.GNZ

/-!
# Campbell's formula for finite Poisson configurations

For a finite intensity on a window, the sum of a function over a Poisson configuration is
integrable exactly when the function is integrable against the intensity. For a diffuse intensity,
the expectation is then the integral against the intensity. The converse integrability implication
matters for log-likelihood ratios, whose expectations can diverge even for two finite intensities.

The Mecke identity `TauCeti.lintegral_sum_erase_poissonConfigLaw` shows that the configuration has
the given intensity in the sense of `TauCeti.HasIntensity`, and Campbell's formula for random
configurations with an intensity applies.

## Main results

* `TauCeti.hasIntensity_poissonConfigLaw` and `TauCeti.hasIntensity_poissonConfigLaw_withDensity`:
  the intensity of a Poisson configuration.
* `TauCeti.intensity_poissonConfigLaw_le`: the upper bound by the intensity, with or without atoms.
* `TauCeti.integrable_sum_poissonConfigLaw_iff` and `TauCeti.integral_sum_poissonConfigLaw`:
  integrability and expectation of a sum over a Poisson configuration.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
  {μ : Measure S} {W : Set S} {f : S → E}

/-- Integrability of a sum over Poisson configurations implies integrability on the window,
even when the intensity has atoms. -/
theorem integrableOn_of_integrable_sum_poissonConfigLaw (hW : μ W ≠ ∞)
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

/-- The mean counting measure of a Poisson configuration is at most its intensity. The inequality
can be strict when the intensity has atoms, since repeated points are discarded. -/
theorem intensity_poissonConfigLaw_le (μ : Measure S) (W : Set S) :
    Measure.intensity (poissonConfigLaw μ W) (fun x ↦ ∑ u ∈ x, Measure.dirac u) ≤
      μ.restrict W := by
  classical
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · simpa [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW, Measure.intensity_def] using
      Measure.zero_le _
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have := isProbabilityMeasure_poissonConfigLaw μ hW
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    ← lintegral_sum_config (X := fun x ↦ x) measurable_id (measurable_one.indicator hA)]
  set g : S → ℝ≥0∞ := A.indicator 1
  have hg : Measurable g := measurable_one.indicator hA
  have hpi (n : ℕ) : ∫⁻ x, ∑ u ∈ toConfig x, g u ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ.restrict W) ≤
      (n + 1 : ℕ) * (μ W ^ n * ∫⁻ u in W, g u ∂μ) := by
    calc
      _ ≤ ∫⁻ x, ∑ i, g (x i) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ.restrict W) :=
        lintegral_mono fun x ↦ by
          rw [toConfig_def]
          exact Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le
      _ = _ := by
        have h (i : Fin (n + 1)) : ∫⁻ x, g (x i) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ.restrict W) =
            μ W ^ n * ∫⁻ u in W, g u ∂μ := by
          refine (lintegral_map (g := Function.eval i) hg (measurable_pi_apply i)).symm.trans ?_
          rw [Measure.pi_map_eval]
          simp
        rw [lintegral_finsetSum (f := fun i (x : Fin (n + 1) → S) ↦ g (x i)) _
          fun i _ ↦ hg.comp (measurable_pi_apply i)]
        simp [h]
  have hone := lintegral_poissonConfigLaw μ W (f := 1) measurable_one
  simp only [Pi.one_apply, lintegral_one, measure_univ] at hone
  rw [lintegral_poissonConfigLaw μ W (measurable_sum_config hg),
    tsum_eq_zero_add' CompleteLattice.summable]
  simp only [toConfig_eq_empty, Finset.sum_empty, lintegral_zero, mul_zero, zero_add]
  calc
    _ ≤ ∑' n : ℕ, (ENNReal.expNeg (μ W) : ℝ≥0∞) / n.factorial * μ W ^ n * ∫⁻ u in W, g u ∂μ :=
      tsum_le_tsum fun n ↦ by
        dsimp only
        grw [hpi n]
        rw [← mul_assoc, Nat.cast_add_one, ENNReal.div_factorial_succ_mul, mul_assoc]
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      simp only [Measure.pi_univ, Measure.restrict_apply_univ, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at hone
      rw [← hone, one_mul]

/-- A sum over a Poisson configuration of finite intensity is integrable exactly when its summand is
integrable against the intensity, even when the intensity has atoms. -/
theorem integrable_sum_poissonConfigLaw_iff (hW : μ W ≠ ∞) :
    Integrable (fun x : Finset S ↦ ∑ u ∈ x, f u) (poissonConfigLaw μ W) ↔
      IntegrableOn f W μ :=
  ⟨integrableOn_of_integrable_sum_poissonConfigLaw hW, fun hf ↦
    (hf.integrable.mono_measure (intensity_poissonConfigLaw_le μ W)).sum_config measurable_id⟩

/-- **Campbell's formula** for the Poisson law on a window of finite diffuse intensity.
When the summand is not integrable, both Bochner integrals take the value zero. -/
theorem integral_sum_poissonConfigLaw [NullSingletonClass (μ.restrict W)] [NormedSpace ℝ E]
    (hW : μ W ≠ ∞) (f : S → E) :
    (∫ x, ∑ u ∈ x, f u ∂poissonConfigLaw μ W) = ∫ u in W, f u ∂μ := by
  by_cases hf : IntegrableOn f W μ
  · simpa using (hasIntensity_poissonConfigLaw hW).integral_sum (by simpa using hf.integrable)
  · rw [integral_undef (mt (integrableOn_of_integrable_sum_poissonConfigLaw hW) hf),
      integral_undef hf]

end TauCeti
