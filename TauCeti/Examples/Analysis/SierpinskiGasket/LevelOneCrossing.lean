/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.LevelOneCrossing
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.MarkovChain.HitBefore

/-!
# The first crossing of the level-one gasket graph in numbers

The simple random walk on the level-`1` graph of the Sierpiński gasket started at the corner `p₀`
first hits `{p₁, p₂}` at time `k + 2` with probability `(1/4) (3/4)^k`. So the time of the hit is
`2`, `3`, `4` with probabilities `1/4`, `3/16`, `9/64`, and the walk is at `p₁` at time `2` with
probability `1/8`. The law of `1 + G` instead of `2 + G`, for `G` geometric with success probability
`1/4`, would have mean `4` instead of `5`.

## References

* M. T. Barlow, *Diffusions on fractals*, in: Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, 1–121, Lemma 2.16.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.SierpinskiGasketLevelOneCrossing

open TauCeti SierpinskiGasket

/-- The probability that the walk started at `p₀` first hits `{p₁, p₂}` at time `k + 2` is
`(1/4) (3/4)^k`. -/
theorem markovChainLaw_levelNetwork_one_real_hittingAfter_eq_add_two (k : ℕ) :
    (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).real
      {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = (k + 2 : ℕ)} =
        1 / 4 * (3 / 4) ^ k := by
  have hp : (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 :=
    fun h ↦ by simpa using congrArg ((↑) : unitInterval → ℝ) h
  have hk : (fun j : ℕ ↦ ((j + 2 : ℕ) : WithTop ℕ)) ⁻¹' {((k + 2 : ℕ) : WithTop ℕ)} = {k} := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Nat.cast_inj]
    omega
  have h := congrArg (fun μ : Measure (WithTop ℕ) ↦ μ.real {((k + 2 : ℕ) : WithTop ℕ)})
    map_hittingAfter_levelNetwork_one_walk
  rw [map_measureReal_apply (measurable_hittingAfter_coord .of_discrete 0) .of_discrete,
    map_measureReal_apply (measurable_of_countable _) .of_discrete, hk,
    geometricMeasure_real_singleton hp] at h
  refine h.trans ?_
  norm_num [mul_comm]

/-- The walk takes the least possible time `2` with probability `1/4`. -/
example : (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).real
    {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = (2 : ℕ)} = 1 / 4 := by
  rw [markovChainLaw_levelNetwork_one_real_hittingAfter_eq_add_two 0]
  norm_num

example : (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).real
    {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = (3 : ℕ)} = 3 / 16 := by
  rw [markovChainLaw_levelNetwork_one_real_hittingAfter_eq_add_two 1]
  norm_num

example : (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).real
    {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = (4 : ℕ)} = 9 / 64 := by
  rw [markovChainLaw_levelNetwork_one_real_hittingAfter_eq_add_two 2]
  norm_num

/-- The walk first hits `{p₁, p₂}` at time `2` and at `p₁` with probability `1/8`. -/
example : (markovChainLaw (Measure.dirac (cornerVertex 1 0)) (levelNetwork 1).walk).real
    {ω | Function.hittingAfter ω {cornerVertex 1 1, cornerVertex 1 2} 0 = (2 : ℕ) ∧
      ω 2 = cornerVertex 1 1} = 1 / 8 := by
  rw [markovChainLaw_levelNetwork_one_real_hittingAfter_eq_and_eq (Or.inl rfl) 0]
  norm_num

/-- The law of `1 + G`, with `G` geometric of success probability `1/4`, has mean `4`, not
`5`, so it is not the law of the crossing time. -/
example (p : unitInterval) (hp : (p : ℝ) = 1 / 4) :
    ∫ k, (k : ℝ) ∂(geometricMeasure p).map (fun k : ℕ ↦ k + 1) = 4 := by
  have h := integral_id_map_cast_geometricMeasure (p := p)
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)] at h
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Nat.cast_add]
  rw [integral_add integrable_cast_geometricMeasure (integrable_const _), h, hp]
  norm_num

end TauCeti.Examples.SierpinskiGasketLevelOneCrossing
