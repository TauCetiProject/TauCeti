/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.Distributions.Sibuya.Basic
import TauCeti.Probability.GeneratingFunction.Laplace

/-!
# The Laplace transform of the Sibuya distribution

The Sibuya law of parameter `α`, carried to `ℝ≥0`, has Laplace transform `1 - (1 - e ^ (-s)) ^ α`
for `s ≥ 0`: this is its generating function at `e ^ (-s)`.

## Main results

* `TauCeti.Probability.laplaceTransform_map_natCast_sibuyaMeasure`: the Laplace transform.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti

namespace Probability

variable {α : ℝ}

/-- The Laplace transform of the Sibuya law is `1 - (1 - e ^ (-s)) ^ α` for `s ≥ 0`. -/
theorem laplaceTransform_map_natCast_sibuyaMeasure (hα : α ∈ Icc 0 1) {s : ℝ} (hs : 0 ≤ s) :
    laplaceTransform ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)) s =
      1 - (1 - Real.exp (-s)) ^ α := by
  rw [Measure.laplaceTransform_map_natCast, pgf_sibuyaMeasure hα]
  rw [Real.abs_exp]
  exact Real.exp_le_one_iff.2 (by linarith)

end Probability

end TauCeti
