/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.LevyProcesses.Triplet

/-!
# Lévy processes with Gaussian marginals

If the law at time `1` of a Lévy process in law is the Gaussian law `N(b, v)`, then its law at
time `t` is `N(t b, t v)`: the triplet `(b, v, 0)` scales to `(t b, t v, 0)`.

The deterministic drift `t ↦ b t` (`TauCeti.IsLevyProcess.drift`) has the triplet `(b, 0, 0)`,
and the zero process the triplet `(0, 0, 0)`: the law at time `1` is the Dirac mass at `b`, the
Gaussian law `N(b, 0)`. These are checked by examples at the end of the file.

## Main results

* `TauCeti.IsLevyProcessInLaw.map_eval_eq_gaussianReal`: if `X 1` has law `N(b, v)`, then `X t`
  has law `N(t b, t v)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

namespace TauCeti.IsLevyProcessInLaw

/-- If `X 1` has the Gaussian law `N(b, v)`, then `X t` has the Gaussian law `N(t b, t v)`. -/
theorem map_eval_eq_gaussianReal (hX : IsLevyProcessInLaw X P) {b : ℝ} {v : ℝ≥0}
    (h1 : P.map (X 1) = gaussianReal b v) (t : ℝ≥0) :
    P.map (X t) = gaussianReal (t * b) (t * v) := by
  rw [← hasLevyTriplet_gaussian_iff, ← LevyTriplet.smul_gaussian]
  exact hX.hasLevyTriplet_map (h1 ▸ hasLevyTriplet_gaussianReal b v) t

end TauCeti.IsLevyProcessInLaw

namespace TauCeti

-- The deterministic drift `t ↦ b t` has the triplet `(b, 0, 0)`.
example [IsProbabilityMeasure P] (b : ℝ) :
    HasLevyTriplet (P.map ((fun t (_ : Ω) ↦ b * t) 1)) (LevyTriplet.gaussian b 0) := by
  simp

-- The zero process has the triplet `(0, 0, 0)`.
example [IsProbabilityMeasure P] :
    HasLevyTriplet (P.map ((0 : ℝ≥0 → Ω → ℝ) 1)) (LevyTriplet.gaussian 0 0) := by
  simp [Pi.zero_def]

end TauCeti
