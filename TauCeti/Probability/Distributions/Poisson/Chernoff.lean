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
every real `t`, so the identity has both Poisson moment bounds
`TauCeti.Probability.HasPoissonUpperMGF` and `TauCeti.Probability.HasPoissonLowerMGF` with
parameter `r` under `Po(ℝ, r)`, with equality in the moment generating function. Every
multiplicative tail bound of `TauCeti.Probability.Moments.Poisson.Tail` therefore applies to it.

## Main results

* `TauCeti.Probability.hasPoissonUpperMGF_id_map_cast_poissonMeasure`,
  `TauCeti.Probability.hasPoissonLowerMGF_id_map_cast_poissonMeasure`: the two Poisson moment
  bounds with parameter `r`.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

/-- Under the real Poisson law `Po(ℝ, r)` the identity has the upper Poisson moment bound with
parameter `r`; its moment generating function is `exp (r (e^t - 1))`, so the bound is an
equality. -/
theorem hasPoissonUpperMGF_id_map_cast_poissonMeasure (r : NNReal) :
    HasPoissonUpperMGF (fun x : ℝ ↦ x) r Po(ℝ, r) :=
  hasPoissonUpperMGF_iff.2 fun t _ ↦ ⟨integrable_exp_mul_id_map_cast_poissonMeasure r t,
    (congrFun (mgf_id_map_cast_poissonMeasure r) t).le⟩

/-- Under the real Poisson law `Po(ℝ, r)` the identity has the lower Poisson moment bound with
parameter `r`; its moment generating function is `exp (r (e^t - 1))`, so the bound is an
equality. -/
theorem hasPoissonLowerMGF_id_map_cast_poissonMeasure (r : NNReal) :
    HasPoissonLowerMGF (fun x : ℝ ↦ x) r Po(ℝ, r) :=
  hasPoissonLowerMGF_iff.2 fun t _ ↦ ⟨integrable_exp_mul_id_map_cast_poissonMeasure r t,
    (congrFun (mgf_id_map_cast_poissonMeasure r) t).le⟩

end TauCeti.Probability
