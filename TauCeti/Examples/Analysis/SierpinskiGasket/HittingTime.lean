/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.HittingTime

import TauCeti.MeasureTheory.Measure.NatCast

/-!
# Hitting times on the first level graphs of the Sierpiński gasket

The mean time that the simple random walk on the level-`n` graph takes from the corner `p₀` to the
corner `p₁` is `2, 10, 50, 250` for `n = 0, 1, 2, 3`. The mean time to reach `p₁` or `p₂` is half
of that; on the level-`1` graph it is `5`.

The law of the time `η` from `p₀` to `p₁` is that of a random sum of crossing times. On the triangle
this gives `ℙ(η = k) = 2 ^ (-k)` for `k ≥ 1`, and on the level-`1` graph `ℙ(η = 2) = 1/8`,
`ℙ(η = 3) = 3/32` and `ℙ(η = 4) = 11/128`. The last value has two parts: `9/128` from the paths
that cross to `p₁` in four steps, and `2/128` from those that first cross to `p₂` in two steps and
then to `p₁` in two more.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.SierpinskiGasket TauCeti.Probability

namespace TauCeti.Examples.SierpinskiGasketHittingTime

example : (levelNetwork 0).walk.meanHittingTime (Measure.dirac (cornerVertex 0 0))
    {cornerVertex 0 1} = 2 := by
  norm_num [meanHittingTime_cornerVertex 0 (zero_ne_one : (0 : Fin 3) ≠ 1)]

example : (levelNetwork 1).walk.meanHittingTime (Measure.dirac (cornerVertex 1 0))
    {cornerVertex 1 1} = 10 := by
  norm_num [meanHittingTime_cornerVertex 1 (zero_ne_one : (0 : Fin 3) ≠ 1)]

example : (levelNetwork 2).walk.meanHittingTime (Measure.dirac (cornerVertex 2 0))
    {cornerVertex 2 1} = 50 := by
  norm_num [meanHittingTime_cornerVertex 2 (zero_ne_one : (0 : Fin 3) ≠ 1)]

example : (levelNetwork 3).walk.meanHittingTime (Measure.dirac (cornerVertex 3 0))
    {cornerVertex 3 1} = 250 := by
  norm_num [meanHittingTime_cornerVertex 3 (zero_ne_one : (0 : Fin 3) ≠ 1)]

example : (levelNetwork 1).walk.meanHittingTime (Measure.dirac (cornerVertex 1 0))
    {cornerVertex 1 1, cornerVertex 1 2} = 5 := by
  norm_num [meanHittingTime_cornerVertex_pair 1 (i := 0) (j := 1) (k := 2) (by decide)
    (by decide) (by decide)]

/-- On the triangle the walk from `p₀` first reaches `p₁` at time `k + 1` with probability
`2 ^ (-(k + 1))`. -/
example (k : ℕ) : walkLaw 0 (cornerVertex 0 0)
    {ω | Function.hittingAfter ω {cornerVertex 0 1} 0 = ((k + 1 : ℕ) : WithTop ℕ)} =
      2⁻¹ ^ (k + 1) := by
  have h := congrArg (· {((k + 1 : ℕ) : WithTop ℕ)})
    (map_hittingAfter_cornerVertex_zero (zero_ne_one : (0 : Fin 3) ≠ 1))
  have hpre : (· + 1) ⁻¹' ({k + 1} : Set ℕ) = {k} := by ext; simp
  simp only [Measure.map_natCast_singleton] at h
  rw [Measure.map_apply (measurable_hittingAfter_coord (measurableSet_singleton _) 0)
      (measurableSet_singleton _), Measure.map_apply (μ := geometricMeasure _) .of_discrete
      (measurableSet_singleton _), hpre, geometricMeasure_half_singleton] at h
  exact h

/-- On the level-`1` graph, the probability that the walk from `p₀` first reaches `p₁` at time `t`,
as a sum over the number `c + 1` of crossings. Each crossing takes at least two steps, so only the
`c < t / 2` contribute. -/
private theorem walkLaw_one_real_hittingAfter_eq (t : ℕ) :
    (walkLaw 1 (cornerVertex 1 0)).real
      {ω | Function.hittingAfter ω {cornerVertex 1 1} 0 = (t : WithTop ℕ)} =
      ∑ c ∈ Finset.range (t / 2), (1 / 2) ^ (c + 1) * (crossingLaw.gwKernel (c + 1)).real {t} := by
  have h := congrArg (·.real {(t : WithTop ℕ)})
    (map_hittingAfter_cornerVertex 1 (zero_ne_one : (0 : Fin 3) ≠ 1))
  -- The masses of the number of crossings.
  have hsucc (c : ℕ) :
      ((geometricMeasure unitInterval.half).map (· + 1)).real {c + 1} = (1 / 2) ^ (c + 1) := by
    have hpre : (· + 1) ⁻¹' ({c + 1} : Set ℕ) = {c} := by ext; simp
    rw [map_measureReal_apply .of_discrete (measurableSet_singleton _), hpre, measureReal_def,
      geometricMeasure_half_singleton]
    simp
  have hzero : ((geometricMeasure unitInterval.half).map (· + 1)).real {0} = 0 := by
    have hpre : (· + 1) ⁻¹' ({0} : Set ℕ) = ∅ := by ext; simp
    rw [map_measureReal_apply .of_discrete (measurableSet_singleton _), hpre, measureReal_empty]
  simp only [measureReal_def, Measure.map_natCast_singleton, pow_one, Measure.gwKernel_one] at h
  rw [Measure.map_apply (measurable_hittingAfter_coord (measurableSet_singleton _) 0)
    (measurableSet_singleton _)] at h
  refine h.trans ?_
  have : SigmaFinite ((geometricMeasure unitInterval.half).map (· + 1)) :=
    IsFiniteMeasure.toSigmaFinite _
  rw [← measureReal_def, Measure.bind_convolutionPower_real_singleton two_pos ae_two_le_crossingLaw,
    Finset.sum_range_succ']
  simp only [hsucc, hzero, zero_mul, add_zero]

/-- `ℙ(η = 2) = 1/8`, `ℙ(η = 3) = 3/32` and `ℙ(η = 4) = 11/128` for the time `η` that the walk on
the level-`1` graph needs to go from `p₀` to `p₁`. -/
theorem walkLaw_one_real_hittingAfter_values :
    (walkLaw 1 (cornerVertex 1 0)).real
        {ω | Function.hittingAfter ω {cornerVertex 1 1} 0 = ((2 : ℕ) : WithTop ℕ)} = 1 / 8 ∧
      (walkLaw 1 (cornerVertex 1 0)).real
        {ω | Function.hittingAfter ω {cornerVertex 1 1} 0 = ((3 : ℕ) : WithTop ℕ)} = 3 / 32 ∧
      (walkLaw 1 (cornerVertex 1 0)).real
        {ω | Function.hittingAfter ω {cornerVertex 1 1} 0 = ((4 : ℕ) : WithTop ℕ)} = 11 / 128 := by
  have h2 := gwKernel_crossingLaw_real_singleton 1 0
  have h3 := gwKernel_crossingLaw_real_singleton 1 1
  have h4 := gwKernel_crossingLaw_real_singleton 1 2
  have k4 := gwKernel_crossingLaw_real_singleton 2 0
  norm_num [-Measure.gwKernel_apply, Nat.choose] at h2 h3 h4 k4
  simp only [walkLaw_one_real_hittingAfter_eq]
  norm_num [-Measure.gwKernel_apply, Finset.sum_range_succ, h2, h3, h4, k4]

end TauCeti.Examples.SierpinskiGasketHittingTime
