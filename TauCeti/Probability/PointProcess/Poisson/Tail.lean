/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Chernoff
import TauCeti.Probability.Moments.Poisson.Tail

/-!
# Tails of the counts of a Poisson random measure

The number of points of a Poisson random measure in a set `A` exceeds a level `R`, at least six
times the intensity of `A`, with probability at most `2 ^ (-R)`. So the counts on a sequence of
growing sets are, at each level proportional to the intensity, exceptional with a probability that
is summable against every power of the intensity.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.measure_ofReal_le_apply_le_two_rpow_neg`.

## References

* M. Mitzenmacher and E. Upfal, *Probability and Computing*, 2nd ed., Cambridge University Press
  (2017), Chapter 4, Theorem 4.4, for the bound `2 ^ (-R)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X} {Λ : Measure X}

/-- **The far upper tail of a Poisson count.** A Poisson random measure gives a set `A` a mass at
least `R`, where `R` is at least six times the intensity of `A`, with probability at most
`2 ^ (-R)`. The set need not be measurable. -/
theorem IsPoissonRandomMeasure.measure_ofReal_le_apply_le_two_rpow_neg
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} {R : ℝ} (hR : 6 * Λ A ≤ ENNReal.ofReal R) :
    P {ω | ENNReal.ofReal R ≤ N ω A} ≤ 2 ^ (-R) := by
  have := h.isProbabilityMeasure
  rcases le_or_gt R 0 with hR0 | hR0
  · refine prob_le_one.trans ?_
    simpa using ENNReal.rpow_le_rpow_of_exponent_le one_le_two (neg_nonneg.2 hR0)
  set B := toMeasurable Λ A
  have hB : MeasurableSet B := measurableSet_toMeasurable Λ A
  have hΛB : Λ B = Λ A := measure_toMeasurable A
  have hfin : Λ B < ∞ := by
    rw [hΛB, lt_top_iff_ne_top]
    intro htop
    simp [htop] at hR
  have h6 : 6 * ((Λ B).toNNReal : ℝ) ≤ R := by
    rw [hΛB]
    simpa [ENNReal.coe_toNNReal_eq_toReal] using ENNReal.toReal_le_of_le_ofReal hR0.le hR
  calc P {ω | ENNReal.ofReal R ≤ N ω A}
      ≤ P {ω | R ≤ (N ω B).toReal} := by
        refine measure_mono_ae ?_
        filter_upwards [h.ae_lt_top hB hfin] with ω hω hω'
        exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1
          (hω'.trans (measure_mono (subset_toMeasurable Λ A)))
    _ = ENNReal.ofReal (P.real {ω | R ≤ (N ω B).toReal}) := by simp
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-R)) := ENNReal.ofReal_le_ofReal
        ((h.hasLaw_toReal hB hfin).hasPoissonUpperMGF_map_cast_poissonMeasure
          |>.measureReal_ge_le_two_rpow_neg h6)
    _ = 2 ^ (-R) := by rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]

end TauCeti.Probability
