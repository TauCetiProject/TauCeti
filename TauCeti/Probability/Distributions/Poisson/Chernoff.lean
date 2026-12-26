/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Moments.Poisson.MGF
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson moment bounds for the Poisson law

The moment generating function of the real Poisson law `Po(ℝ, r)` is `exp (r (e^t - 1))` for
every real `t`, so every real random variable with law `Po(ℝ, r)` has both Poisson moment bounds
`TauCeti.Probability.HasPoissonUpperMGF` and `TauCeti.Probability.HasPoissonLowerMGF` with
parameter `r`, with equality in the moment generating function. Every multiplicative tail bound
of `TauCeti.Probability.Moments.Poisson.Tail` therefore applies to it.

## Main results

* `ProbabilityTheory.HasLaw.hasPoissonUpperMGF_map_cast_poissonMeasure`,
  `ProbabilityTheory.HasLaw.hasPoissonLowerMGF_map_cast_poissonMeasure`: the two Poisson moment
  bounds with parameter `r` for a random variable with law `Po(ℝ, r)`.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : NNReal}

/-- A real random variable with the Poisson law `Po(ℝ, r)` has the upper Poisson moment bound
with parameter `r`; its moment generating function is `exp (r (e^t - 1))`, so the bound is an
equality. -/
theorem hasPoissonUpperMGF_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) :
    HasPoissonUpperMGF X r P :=
  hasPoissonUpperMGF_iff.2 fun t _ ↦ ⟨hX.integrable_exp_mul_map_cast_poissonMeasure t,
    (congrFun hX.mgf_map_cast_poissonMeasure t).le⟩

/-- A real random variable with the Poisson law `Po(ℝ, r)` has the lower Poisson moment bound
with parameter `r`; its moment generating function is `exp (r (e^t - 1))`, so the bound is an
equality. -/
theorem hasPoissonLowerMGF_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) :
    HasPoissonLowerMGF X r P :=
  hasPoissonLowerMGF_iff.2 fun t _ ↦ ⟨hX.integrable_exp_mul_map_cast_poissonMeasure t,
    (congrFun hX.mgf_map_cast_poissonMeasure t).le⟩

end ProbabilityTheory.HasLaw
