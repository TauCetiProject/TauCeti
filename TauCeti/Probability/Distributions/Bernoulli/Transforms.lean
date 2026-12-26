/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Moments.Basic

/-!
# The moment-generating function of a two-point random variable

A real random variable which is `a` with probability `p` and `b` with probability `1 - p` has the
moment-generating function `t ↦ p * exp (t * a) + (1 - p) * exp (t * b)`
(`ProbabilityTheory.HasLaw.mgf_eq_of_bernoulliMeasure`). The case `a = 1`, `b = 0` is
`ProbabilityTheory.HasLaw.mgf_bernoulliMeasure`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- The moment-generating function of a real random variable with the Bernoulli law on arbitrary
atoms `a` and `b`. -/
theorem HasLaw.mgf_eq_of_bernoulliMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} {p : unitInterval} (h : HasLaw X Ber(a, b, p) P) (t : ℝ) :
    mgf X P t = p * Real.exp (t * a) + (1 - p) * Real.exp (t * b) := by
  rw [h.mgf_eq, mgf, integral_bernoulliMeasure]
  simp

end ProbabilityTheory
