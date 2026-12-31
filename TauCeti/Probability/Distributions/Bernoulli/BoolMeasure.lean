/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.MeasureTheory.Measure.Bool.BoolMeasure
import TauCeti.MeasureTheory.Measure.Bool

/-!
# Bernoulli laws on `Bool` as measures with given masses

The Bernoulli law on `Bool` with mass `p` at `true` is the measure `TauCeti.boolMeasure` with masses
`1 - p` at `false` and `p` at `true`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.Probability

/-- The Bernoulli law with mass `p` at `true` as a `boolMeasure`. -/
theorem bernoulliMeasure_true_false_eq_boolMeasure (p : I) :
    bernoulliMeasure true false p = boolMeasure (ENNReal.ofReal (1 - p)) (ENNReal.ofReal p) := by
  ext
  · rw [boolMeasure_apply_false, ← ofReal_measureReal]
    simp
  · rw [boolMeasure_apply_true, ← ofReal_measureReal]
    simp

end TauCeti.Probability
