/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Gram arrays

A family of points `(x i, a i)` of `H × [0, ∞)`, where `H` is a real inner product space, has a Gram
array with a term added on the diagonal: its entry at `(i, j)` is `⟪x i, x j⟫`, plus `a i` if
`i = j`. The Dovbysh–Sudakov theorem writes the law of every jointly exchangeable positive
semidefinite array as a mixture of laws of such arrays, for independent points with the same law.

## Main results

* `TauCeti.Probability.measurable_gram_add_diag`: the array is a measurable function of the points.
-/

public section

open TopologicalSpace
open scoped InnerProductSpace NNReal

namespace TauCeti.Probability

/-- The array with entries `⟪x i, x j⟫`, plus `a i` if `i = j`, is a measurable function of the
family `(x i, a i)`, if the space of the `x i` is second countable. -/
theorem measurable_gram_add_diag {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SecondCountableTopology H] [MeasurableSpace H]
    [OpensMeasurableSpace H] : Measurable fun (s : ι → H × ℝ≥0) (p : ι × ι) ↦
      ⟪(s p.1).1, (s p.2).1⟫_ℝ + if p.1 = p.2 then ((s p.1).2 : ℝ) else 0 := by
  refine Measurable.of_eval fun p ↦ ?_
  split_ifs <;> fun_prop

end TauCeti.Probability
