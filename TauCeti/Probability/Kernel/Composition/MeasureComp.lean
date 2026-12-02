/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Composing a kernel with a pushforward measure

Composing a kernel `κ` with the pushforward `μ.map f` is the same as composing the pulled-back
kernel `κ.comap f hf` with `μ`. This is the measure counterpart of Mathlib's
`ProbabilityTheory.Kernel.comp_map`, which states the same reindexing for a composition of kernels.

## Main statements

* `MeasureTheory.Measure.comp_map` — `κ ∘ₘ μ.map f = κ.comap f hf ∘ₘ μ`.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Composing a kernel with a pushforward measure `μ.map f` is composing the kernel pulled back
along `f` with `μ`. -/
theorem comp_map (μ : Measure α) (κ : Kernel β γ) {f : α → β} (hf : Measurable f) :
    κ ∘ₘ μ.map f = κ.comap f hf ∘ₘ μ := by
  rw [← Kernel.comp_deterministic_eq_comap _ hf, ← comp_assoc, deterministic_comp_eq_map]

end MeasureTheory.Measure
