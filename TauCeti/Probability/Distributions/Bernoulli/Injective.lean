/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli

/-!
# The parameter of a Bernoulli law

For two different points `x` and `y`, which a measurable set separates, the Bernoulli law
`Ber(x, y, p)` determines its parameter `p`.

## Main results

* `TauCeti.Probability.bernoulliMeasure_inj`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace TauCeti.Probability

/-- Two Bernoulli laws on the same two different points are equal exactly when their parameters
are. -/
@[simp]
theorem bernoulliMeasure_inj {α : Type*} [MeasurableSpace α] [MeasurableSpace.SeparatesPoints α]
    {x y : α} (h : x ≠ y) {p q : I} : Ber(x, y, p) = Ber(x, y, q) ↔ p = q := by
  refine ⟨fun hpq ↦ Subtype.ext ?_, fun hpq ↦ hpq ▸ rfl⟩
  obtain ⟨s, hs, hx, hy⟩ := MeasurableSpace.exists_measurableSet_of_ne h
  simpa only [bernoulliMeasure_real_apply_of_mem_of_notMem _ hs hx hy] using
    congrArg (fun m : Measure α ↦ m.real s) hpq

end TauCeti.Probability
