/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.SizeBias
public import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Approximation.Poisson.LeCam

/-!
# The size-bias bound for Poisson approximation is attained by indicators

Let `W` be an indicator with success probability `p`. The constant `Wˢ = 1` is a size-bias coupling
of `W`, since `W f(W) = W f(1)`. The bound of `TauCeti.Probability.tvDist_le_of_sizeBias` is then
`2 (1 - e^(-p)) E|W + 1 - 1| = 2 p (1 - e^(-p))`, which is the exact total variation distance
between the law of `W` and the Poisson law with mean `p`. So the factor `2 (1 - e^(-λ))` in that
bound cannot be lowered for any mean `0 < λ ≤ 1`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval TauCeti.Probability

namespace TauCeti.Examples.PoissonSizeBias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℕ} {p : I}

/-- For an indicator `W` with success probability `p`, the constant `1` is a size-bias coupling:
`E[W f(W)] = p E[f(1)]`. -/
theorem integral_mul_comp_eq_of_hasLaw_bernoulliMeasure
    (hW : HasLaw W (bernoulliMeasure (1 : ℕ) 0 p) P) (f : ℕ → ℝ) :
    ∫ ω, (W ω : ℝ) * f (W ω) ∂P = unitInterval.toNNReal p * ∫ _, f 1 ∂P := by
  have := hW.isProbabilityMeasure
  have h := hW.integral_comp (f := fun k : ℕ ↦ (k : ℝ) * f k)
    (measurable_of_countable _).aestronglyMeasurable
  simp only [Function.comp_def] at h
  rw [h, integral_bernoulliMeasure]
  simp

/-- **The size-bias bound is attained.** For an indicator `W` with success probability `p` and its
size-bias coupling `Wˢ = 1`, the bound of `TauCeti.Probability.tvDist_le_of_sizeBias` is an
equality. -/
theorem tvDist_map_eq_of_hasLaw_bernoulliMeasure
    (hW : HasLaw W (bernoulliMeasure (1 : ℕ) 0 p) P) :
    tvDist (P.map W) (poissonMeasure (unitInterval.toNNReal p)) =
      2 * (1 - Real.exp (-(unitInterval.toNNReal p : ℝ))) *
        ∫ ω, |(W ω : ℝ) + 1 - (1 : ℕ)| ∂P := by
  have h := integral_mul_comp_eq_of_hasLaw_bernoulliMeasure hW fun _ ↦ 1
  have := hW.isProbabilityMeasure
  rw [hW.map_eq, tvDist_bernoulliMeasure_poissonMeasure]
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  simp only [Nat.cast_one, add_sub_cancel_right, Nat.abs_cast, h, unitInterval.coe_toNNReal]
  ring

end TauCeti.Examples.PoissonSizeBias
