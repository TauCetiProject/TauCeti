/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of natural-number-valued functions

A function `W` with values in `ℕ` is almost everywhere measurable as soon as its cast to a normed
ring of characteristic zero, such as `ℝ`, is integrable
(`MeasureTheory.Integrable.aemeasurable_of_natCast`).
-/

public section

namespace MeasureTheory

/-- A function with values in `ℕ` whose cast to a normed ring of characteristic zero is integrable
is almost everywhere measurable. -/
theorem Integrable.aemeasurable_of_natCast {Ω R : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedRing R] [CharZero R] {W : Ω → ℕ} (h : Integrable (fun ω ↦ (W ω : R)) μ) :
    AEMeasurable W μ := by
  borelize R
  exact (MeasurableEmbedding.natCast (α := R)).aemeasurable_comp_iff.1 h.aemeasurable

end MeasureTheory
