/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.GaltonWatson.Survival.Yaglom
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# Examples: critical Galton–Watson processes with Poisson offspring

For the Poisson offspring law of mean one, which has variance one, Kolmogorov's estimate
`MeasureTheory.Measure.IsGaltonWatson.tendsto_mul_measureReal_pos` gives `n P(Z n > 0) → 2`, and
Yaglom's limit law `MeasureTheory.Measure.IsGaltonWatson.yaglom` gives that `Z n / n` given
`Z n > 0` converges weakly to the exponential law of rate `2`, that is, of mean `1 / 2`.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open scoped BoundedContinuousFunction Topology ProbabilityTheory

namespace TauCeti.Examples.GaltonWatsonYaglom

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- The Poisson offspring law of rate one has mean one. -/
theorem offspringMean_poissonMeasure_one : (poissonMeasure 1).offspringMean = 1 := by
  simp [offspringMean_def, lintegral_natCast_poissonMeasure]

/-- The Poisson law of rate one is not the point mass at one. -/
theorem poissonMeasure_one_singleton_one_ne_one : poissonMeasure 1 {1} ≠ 1 := by
  simp [poissonMeasure_singleton]

-- With Poisson offspring of mean one, `n P(Z n > 0) → 2`.
example (h : IsGaltonWatson (poissonMeasure 1) Z μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real {ω | 0 < Z n ω}) atTop (𝓝 2) := by
  simpa using h.tendsto_mul_measureReal_pos offspringMean_poissonMeasure_one
    poissonMeasure_one_singleton_one_ne_one

-- With Poisson offspring of mean one, `Z n / n` given `Z n > 0` converges weakly to the
-- exponential law of rate `2`.
example (h : IsGaltonWatson (poissonMeasure 1) Z μ) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, g ((Z n ω : ℝ) / n) ∂μ[|{ω | 0 < Z n ω}]) atTop
      (𝓝 (∫ x, g x ∂expMeasure 2)) := by
  have hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (by exact_mod_cast integrable_natCast_rpow_poissonMeasure 1 2)
  simpa using h.yaglom offspringMean_poissonMeasure_one hL2
    poissonMeasure_one_singleton_one_ne_one g

end TauCeti.Examples.GaltonWatsonYaglom
