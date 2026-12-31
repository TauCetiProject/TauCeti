/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Probability.PointProcess.Poisson.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Poisson.Chernoff
import TauCeti.Probability.Moments.Poisson.Tail

/-!
# Tails of the counts of a Poisson random measure

The number of points of a Poisson random measure in a set `A` exceeds a level `R`, at least six
times the intensity of `A`, with probability at most `2 ^ (-R)`.

For a Poisson random measure on `E × X`, where `E` is a normed space of dimension `d > 0` and the
intensity is the product of a Haar measure and a finite measure, the intensity of the cylinder over
a ball of radius `r` is a constant times `r ^ d`. So for a small enough `c > 0` the ball of radius
`c * R` holds at least `R ^ d` centres with probability at most `2 ^ (-R ^ d)`, for every `R ≥ 0`.
Along the radii `R = 2 ^ n` these bounds are summable against every geometric weight.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.measure_ofReal_le_apply_le_two_rpow_neg`: the bound
  on the tail of the count of a set.
* `TauCeti.Probability.IsPoissonRandomMeasure.exists_measure_ofReal_pow_le_apply_ball_prod_le`: the
  bound for the number of centres in a ball.

## References

* M. Mitzenmacher and E. Upfal, *Probability and Computing*, 2nd ed., Cambridge University Press
  (2017), Chapter 4, Theorem 4.4, for the bound `2 ^ (-R)`.
-/

public section

open MeasureTheory Measure Metric Module ProbabilityTheory Set
open scoped ENNReal NNReal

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
    rw [hΛB]
    exact ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR)
      (by norm_num)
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

/-- **Balls with many centres are unlikely.** Let the intensity of a Poisson random measure on
`E × X` be the product of a Haar measure on a real normed space `E` of dimension `d > 0` and a
finite measure on `X`. Then there is `c > 0` such that every ball of radius `c * R`, for `R ≥ 0`,
holds at least `R ^ d` centres with probability at most `2 ^ (-R ^ d)`. -/
theorem IsPoissonRandomMeasure.exists_measure_ofReal_pow_le_apply_ball_prod_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {ν : Measure X}
    [IsFiniteMeasure ν] {N : Ω → Measure (E × X)} (h : IsPoissonRandomMeasure P N (m.prod ν)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : E) (R : ℝ), 0 ≤ R →
      P {ω | ENNReal.ofReal (R ^ finrank ℝ E) ≤ N ω (ball x (c * R) ×ˢ univ)} ≤
        2 ^ (-R ^ finrank ℝ E) := by
  -- `a` is the intensity of the cylinder over the unit ball.
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ≥0∞) = m (ball 0 1) * ν univ :=
    ⟨_, ENNReal.coe_toNNReal (ENNReal.mul_ne_top measure_ball_lt_top.ne (measure_ne_top ν _))⟩
  have hc1 : (6 * (a : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [a.coe_nonneg])
  refine ⟨(6 * a + 1)⁻¹, by positivity, fun x R hR ↦
    h.measure_ofReal_le_apply_le_two_rpow_neg ?_⟩
  rw [prod_prod, addHaar_ball m x (by positivity), mul_assoc, ← ha, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 6,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 6 * (((6 * (a : ℝ) + 1)⁻¹ * R) ^ finrank ℝ E * a)
      = (6 * (a : ℝ) + 1)⁻¹ ^ finrank ℝ E * (6 * a) * R ^ finrank ℝ E := by ring
    _ ≤ (6 * (a : ℝ) + 1)⁻¹ * (6 * a) * R ^ finrank ℝ E := by
        gcongr
        exact pow_le_of_le_one (by positivity) hc1 finrank_pos.ne'
    _ ≤ 1 * R ^ finrank ℝ E := by
        gcongr
        rw [inv_mul_le_one₀ (by positivity)]
        linarith
    _ = R ^ finrank ℝ E := one_mul _

end TauCeti.Probability
