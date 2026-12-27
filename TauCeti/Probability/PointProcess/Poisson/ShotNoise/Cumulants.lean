/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Cumulants
public import TauCeti.Probability.RandomMeasure.ShotNoise.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.MeasureTheory.Integral.Exp.SubOne

/-!
# Cumulants of marked Poisson shot noise

For an integrable, essentially bounded response, every positive-order cumulant of
`markedShotNoise` is independent of the observation time. When the mark measure is a
probability measure, the cumulant of order `n` is the arrival rate times the integral of
the `n`-th power of the response over time and marks. The formulas also hold at rate zero.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Probability.IsPoissonRandomMeasure

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} {N : Ω → Measure (ℝ × E)} {ν : Measure E} {r : ℝ≥0} {g : ℝ × E → ℝ} {C : ℝ}

/-- The cumulant generating function of marked Poisson shot noise at time `t`. -/
theorem cgf_markedShotNoise (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C) (t θ : ℝ) :
    cgf (markedShotNoise g N t) P θ =
      r * ∫ p, (exp (θ * g p) - 1) ∂(volume.prod ν) := by
  have hT := measurePreserving_sub_left_mark ν t
  have hf := (hT.integrable_comp_of_integrable hg).smul_measure_nnreal (c := r)
  simp only [Function.comp_def] at hf
  rw [markedShotNoise_def, h.cgf_integral hf (Measure.ae_smul_measure
    (hT.quasiMeasurePreserving.ae hC) r), integral_smul_nnreal_measure, NNReal.smul_def,
    smul_eq_mul]
  exact congrArg ((r : ℝ) * ·) (hT.hasLaw.integral_comp
    ((by fun_prop : Continuous fun y : ℝ ↦ exp (θ * y) - 1).comp_aestronglyMeasurable hg.1))

/-- Campbell's formula for the cumulant of any positive order of marked Poisson shot noise. -/
theorem iteratedDeriv_cgf_markedShotNoise_zero (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (hC : ∀ᵐ p ∂volume.prod ν, |g p| ≤ C)
    (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    iteratedDeriv n (cgf (markedShotNoise g N t) P) 0 =
      r * ∫ p, g p ^ n ∂(volume.prod ν) := by
  rw [funext (h.cgf_markedShotNoise hg hC t), iteratedDeriv_const_mul_field,
    MeasureTheory.iteratedDeriv_integral_exp_mul_sub_one hg hC hn]
  simp

end TauCeti.Probability.IsPoissonRandomMeasure
