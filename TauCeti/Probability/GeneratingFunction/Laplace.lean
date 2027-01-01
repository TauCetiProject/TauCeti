/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.GeneratingFunction

/-!
# Laplace transforms of laws on `ℕ`

The Laplace transform of a law on `ℕ`, seen as a law on `ℝ≥0`, is its generating function at
`e ^ (-s)`. This is the counterpart for `TauCeti.laplaceTransform` of
`TauCeti.Probability.mgf_id_map_natCast`.

## Main results

* `MeasureTheory.Measure.laplaceTransform_map_natCast`: the Laplace transform of the image in `ℝ≥0`
  of a measure on `ℕ`.
-/

public section

open TauCeti TauCeti.Probability
open scoped NNReal

namespace MeasureTheory.Measure

/-- The Laplace transform at `s` of the image in `ℝ≥0` of a measure on `ℕ` is its generating
function at `e ^ (-s)`. When the integrals diverge, both sides are `0`. -/
theorem laplaceTransform_map_natCast (ν : Measure ℕ) (s : ℝ) :
    laplaceTransform (ν.map ((↑) : ℕ → ℝ≥0)) s = pgf id ν (Real.exp (-s)) := by
  rw [laplaceTransform_apply, integral_map (measurable_of_countable _).aemeasurable
    (by fun_prop), pgf_def]
  simp only [NNReal.coe_natCast, id_eq, ← neg_mul, ← Real.exp_natCast_mul, mul_comm]

end MeasureTheory.Measure
