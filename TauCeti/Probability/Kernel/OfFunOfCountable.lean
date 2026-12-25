/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Basic

/-!
# Kernels from functions on a countable space

On a countable space with measurable singletons, Mathlib's
`ProbabilityTheory.Kernel.ofFunOfCountable` turns an arbitrary family of measures into a kernel.
This file records its evaluation and when it is a Markov kernel.

## Main results

* `ProbabilityTheory.Kernel.ofFunOfCountable_apply`: `ofFunOfCountable f a = f a`.
* `ProbabilityTheory.Kernel.isMarkovKernel_ofFunOfCountable`: a family of probability measures
  gives a Markov kernel.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α]
  [MeasurableSingletonClass α]

/-- The kernel `ofFunOfCountable f` evaluates at `a` to the measure `f a`. -/
@[simp]
theorem ofFunOfCountable_apply (f : α → Measure β) (a : α) : ofFunOfCountable f a = f a :=
  (rfl)

/-- A family of probability measures on a countable space is a Markov kernel. -/
theorem isMarkovKernel_ofFunOfCountable {f : α → Measure β}
    (hf : ∀ a, IsProbabilityMeasure (f a)) : IsMarkovKernel (ofFunOfCountable f) :=
  ⟨fun a ↦ by simpa using hf a⟩

end ProbabilityTheory.Kernel
