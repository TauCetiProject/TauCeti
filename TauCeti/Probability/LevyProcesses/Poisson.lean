/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Poisson
public import TauCeti.Probability.LevyProcesses.Triplet

/-!
# Lévy processes with Poisson marginals

If the law at time `1` of a Lévy process in law is the Poisson law of mean `r`, pushed to `ℝ`,
then its law at time `t` is the Poisson law of mean `t r`: the triplet `(r, 0, r δ₁)` scales to
`(t r, 0, t r δ₁)`.

## Main results

* `TauCeti.IsLevyProcessInLaw.map_eval_eq_map_cast_poissonMeasure`: if `X 1` has the Poisson law
  of mean `r`, then `X t` has the Poisson law of mean `t r`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

namespace TauCeti.IsLevyProcessInLaw

/-- If `X 1` has the Poisson law of mean `r`, then `X t` has the Poisson law of mean `t r`. -/
theorem map_eval_eq_map_cast_poissonMeasure (hX : IsLevyProcessInLaw X P) {r : ℝ≥0}
    (h1 : P.map (X 1) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (t : ℝ≥0) :
    P.map (X t) = (poissonMeasure (t * r)).map (Nat.cast : ℕ → ℝ) := by
  rw [← hasLevyTriplet_poisson_iff, ← LevyTriplet.smul_poisson]
  exact hX.hasLevyTriplet_map (h1 ▸ hasLevyTriplet_map_cast_poissonMeasure r) t

end TauCeti.IsLevyProcessInLaw
