/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.ShotNoise.Basic
import TauCeti.Probability.PointProcess.Poisson.Cumulants
import TauCeti.Probability.PointProcess.Poisson.ComplexMGF

/-!
# Cumulants of marked Poisson shot noise

For an integrable, essentially bounded response, the cumulant generating function of
`markedShotNoise` and all its derivatives are independent of the observation time.
The cumulant of order `n ≥ 1` is the arrival rate times the integral of the `n`-th power
of the response over time and marks. The formulas hold for any mark measure and include
rate zero.

As in `AEMeasurable.integral_markedShotNoise`, the reflection
`measurePreserving_sub_left_mark` removes the observation time from the integral.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Probability.IsPoissonRandomMeasure

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} {N : Ω → Measure (ℝ × E)} {ν : Measure E} {r : ℝ≥0} {g : ℝ × E → ℝ} {C : ℝ}

/-- Reflection preserves the two hypotheses of the Poisson exponential formula, even
after scaling the intensity by the arrival rate. -/
private theorem _root_.MeasureTheory.Integrable.integrable_and_ae_abs_le_sub_left_mark
    (hg : Integrable g (volume.prod ν))
    (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C) (r : ℝ≥0) (t : ℝ) :
    Integrable (fun p : ℝ × E ↦ g (t - p.1, p.2)) (r • volume.prod ν) ∧
      ∀ᵐ p ∂r • volume.prod ν, |g (t - p.1, p.2)| ≤ C := by
  have hT := measurePreserving_sub_left_mark ν t
  exact ⟨(hT.integrable_comp_of_integrable hg).smul_measure_nnreal,
    Measure.ae_smul_measure (hT.quasiMeasurePreserving.ae hC) r⟩

/-- Marked Poisson shot noise admits exponential moments at every real parameter. -/
theorem integrable_exp_mul_markedShotNoise (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C) (t θ : ℝ) :
    Integrable (fun ω ↦ exp (θ * markedShotNoise g N t ω)) P := by
  obtain ⟨hf, hb⟩ := hg.integrable_and_ae_abs_le_sub_left_mark hC r t
  rw [markedShotNoise_def]
  exact h.integrable_exp_mul_integral hf hb θ

/-- The cumulant generating function of marked Poisson shot noise at time `t`. -/
theorem cgf_markedShotNoise (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C) (t θ : ℝ) :
    cgf (markedShotNoise g N t) P θ =
      r * ∫ p, (exp (θ * g p) - 1) ∂(volume.prod ν) := by
  obtain ⟨hf, hb⟩ := hg.integrable_and_ae_abs_le_sub_left_mark hC r t
  rw [markedShotNoise_def, h.cgf_integral hf hb, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul]
  exact congrArg ((r : ℝ) * ·) ((measurePreserving_sub_left_mark ν t).hasLaw.integral_comp
    ((by fun_prop : Continuous fun y : ℝ ↦ exp (θ * y) - 1).comp_aestronglyMeasurable hg.1))

/-- Positive-order derivatives of the shot-noise cumulant generating function are
exponentially weighted moments of the response times the arrival rate. -/
theorem iteratedDeriv_cgf_markedShotNoise (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C)
    (t : ℝ) {n : ℕ} (hn : n ≠ 0) (θ : ℝ) :
    iteratedDeriv n (cgf (markedShotNoise g N t) P) θ =
      r * ∫ p, g p ^ n * exp (θ * g p) ∂(volume.prod ν) := by
  obtain ⟨hf, hb⟩ := hg.integrable_and_ae_abs_le_sub_left_mark hC r t
  rw [markedShotNoise_def, h.iteratedDeriv_cgf_integral hf hb hn,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  exact congrArg ((r : ℝ) * ·) ((measurePreserving_sub_left_mark ν t).hasLaw.integral_comp
    ((by fun_prop : Continuous fun y : ℝ ↦ y ^ n * exp (θ * y)).comp_aestronglyMeasurable hg.1))

/-- Campbell's formula for the cumulant of any positive order of marked Poisson shot noise. -/
theorem iteratedDeriv_cgf_markedShotNoise_zero (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C)
    (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    iteratedDeriv n (cgf (markedShotNoise g N t) P) 0 =
      r * ∫ p, g p ^ n ∂(volume.prod ν) := by
  simpa using h.iteratedDeriv_cgf_markedShotNoise hg hC t hn 0

end TauCeti.Probability.IsPoissonRandomMeasure
