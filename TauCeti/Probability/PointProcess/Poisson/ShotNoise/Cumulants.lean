/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.ShotNoise.Basic
import TauCeti.MeasureTheory.Integral.Exp.SubOne
import TauCeti.Probability.PointProcess.Poisson.Cumulants
import TauCeti.Probability.PointProcess.Poisson.ComplexMGF

/-!
# Cumulants of marked Poisson shot noise

For Poisson intensity `r • volume.prod ν` and an integrable, essentially bounded response,
the cumulant generating function of `markedShotNoise` and all its derivatives are independent
of the observation time. The cumulant of order `n ≥ 1` is `r` times the integral of the
`n`-th power of the response against `volume.prod ν`. The formulas hold for any mark measure
`ν` and include `r = 0`. When `ν` is a probability measure, `r` is the arrival rate.

As in `AEMeasurable.integral_markedShotNoise`, the reflection
`measurePreserving_sub_left_mark` removes the observation time from the integral.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Probability.IsPoissonRandomMeasure

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} {N : Ω → Measure (ℝ × E)} {ν : Measure E} {r : ℝ≥0} {g : ℝ × E → ℝ} {C : ℝ}

/-- Marked Poisson shot noise admits exponential moments at every real parameter. -/
theorem integrable_exp_mul_markedShotNoise (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C) (t θ : ℝ) :
    Integrable (fun ω ↦ exp (θ * markedShotNoise g N t ω)) P := by
  have hT := measurePreserving_sub_left_mark ν t
  rw [markedShotNoise_def]
  exact h.integrable_exp_mul_integral (hT.integrable_comp_of_integrable hg).smul_measure_nnreal
    (Measure.ae_smul_measure (hT.quasiMeasurePreserving.ae hC) r) θ

/-- The cumulant generating function of marked Poisson shot noise at time `t`. -/
theorem cgf_markedShotNoise (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C) (t θ : ℝ) :
    cgf (markedShotNoise g N t) P θ =
      r * ∫ p, (exp (θ * g p) - 1) ∂(volume.prod ν) := by
  have hT := measurePreserving_sub_left_mark ν t
  have hf := (hT.integrable_comp_of_integrable hg).smul_measure_nnreal (c := r)
  have hb := Measure.ae_smul_measure (hT.quasiMeasurePreserving.ae hC) r
  rw [Function.comp_def] at hf
  rw [markedShotNoise_def, h.cgf_integral hf hb, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul]
  exact congrArg ((r : ℝ) * ·) (hT.hasLaw.integral_comp
    ((by fun_prop : Continuous fun y : ℝ ↦ exp (θ * y) - 1).comp_aestronglyMeasurable hg.1))

/-- For `n ≥ 1`, the `n`-th derivative of the shot-noise cumulant generating function at `θ`
is `r` times the integral of `g p ^ n * exp (θ * g p)` against `volume.prod ν`. -/
theorem iteratedDeriv_cgf_markedShotNoise (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C)
    (t : ℝ) {n : ℕ} (hn : n ≠ 0) (θ : ℝ) :
    iteratedDeriv n (cgf (markedShotNoise g N t) P) θ =
      r * ∫ p, g p ^ n * exp (θ * g p) ∂(volume.prod ν) := by
  rw [funext (h.cgf_markedShotNoise hg hC t), iteratedDeriv_const_mul_field,
    hg.iteratedDeriv_integral_exp_mul_sub_one hC hn]

/-- Campbell's cumulant formula for marked Poisson shot noise. At order zero both sides
vanish since the time-mark measure has zero or infinite mass and the integral is totalized. -/
theorem iteratedDeriv_cgf_markedShotNoise_zero (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C)
    (t : ℝ) (n : ℕ) :
    iteratedDeriv n (cgf (markedShotNoise g N t) P) 0 =
      r * ∫ p, g p ^ n ∂(volume.prod ν) := by
  by_cases hn : n = 0
  · rw [hn, iteratedDeriv_zero, h.cgf_markedShotNoise hg hC]
    simp only [zero_mul, exp_zero, sub_self, integral_zero, mul_zero, pow_zero, integral_const]
    by_cases hν : SFinite ν
    · rw [← Set.univ_prod_univ, measureReal_prod_prod]
      simp [measureReal_def]
    · simp [Measure.prod_eq_zero_of_not_sfinite hν]
  · simpa using h.iteratedDeriv_cgf_markedShotNoise hg hC t hn 0

end TauCeti.Probability.IsPoissonRandomMeasure
