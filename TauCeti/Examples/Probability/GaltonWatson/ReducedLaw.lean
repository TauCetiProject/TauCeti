/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.GenerationSize
public import TauCeti.Probability.GaltonWatson.ReducedLaw

/-!
# Examples: the offspring law of the surviving lines of descent

Worked values of the reduced offspring law `MeasureTheory.Measure.reducedLaw`.

* `ν = ¼ δ₀ + ¼ δ₁ + ½ δ₂`, of extinction probability `½`: the reduced law is `¾ δ₁ + ¼ δ₂`, with
  generating function `3 s / 4 + s² / 4` and mean `5 / 4`, the mean of `ν`.
* `ν = δ₁`, of extinction probability `0`: the reduced law is `δ₁`. The mean of `ν` is `1`, so the
  condition for the reduced law to be a probability measure is `q < 1`, not that the mean exceeds
  `1`.
* `ν = δ₀`, of extinction probability `1`: the reduced law is the zero measure.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 5.28.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.GaltonWatsonReducedLaw

open GaltonWatsonGenerationSize

/-- The generating function of the reduced law of `¼ δ₀ + ¼ δ₁ + ½ δ₂` is `3 s / 4 + s² / 4`. -/
theorem pgf_reducedLaw_offspringLaw {s : ℝ} (hs : |s| ≤ 1) :
    pgf id offspringLaw.reducedLaw s = 3 / 4 * s + 1 / 4 * s ^ 2 := by
  rw [pgf_reducedLaw _ hs, extinctionProb_offspringLaw, pgf_offspringLaw]
  ring

/-- The reduced law of `¼ δ₀ + ¼ δ₁ + ½ δ₂` is `¾ δ₁ + ¼ δ₂`. -/
theorem reducedLaw_offspringLaw :
    offspringLaw.reducedLaw = (3 / 4 : ℝ≥0∞) • dirac 1 + (4⁻¹ : ℝ≥0∞) • dirac 2 := by
  have h34 : (3 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
  have : IsFiniteMeasure ((3 / 4 : ℝ≥0∞) • dirac 1 : Measure ℕ) := smul_finite _ h34
  have : IsFiniteMeasure ((4⁻¹ : ℝ≥0∞) • dirac 2 : Measure ℕ) := smul_finite _ (by simp)
  refine measure_eq_of_pgf_eqOn fun s hs ↦ ?_
  have hs' : |s| ≤ 1 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
  rw [pgf_reducedLaw_offspringLaw hs', pgf_def,
    integral_add_measure (integrable_pow_of_abs_le_one aemeasurable_id hs')
      (integrable_pow_of_abs_le_one aemeasurable_id hs')]
  simp [ENNReal.toReal_div]

/-- The reduced law of `¼ δ₀ + ¼ δ₁ + ½ δ₂` has the mean `5 / 4` of that law. -/
example : offspringLaw.reducedLaw.offspringMean = 5 / 4 := by
  rw [offspringMean_reducedLaw (by rw [extinctionProb_offspringLaw]; norm_num), offspringLaw_def]
  simp only [offspringMean_add, offspringMean_smul, offspringMean_dirac, smul_eq_mul]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

/-- With offspring law `δ₁` every line of descent is infinite, and the reduced law is `δ₁`. -/
example : (dirac 1 : Measure ℕ).reducedLaw = dirac 1 := by
  simp

/-- With offspring law `δ₀` no line of descent is infinite, and the reduced law is the zero
measure. -/
example : (dirac 0 : Measure ℕ).reducedLaw = 0 := by
  simp

end TauCeti.Examples.GaltonWatsonReducedLaw
