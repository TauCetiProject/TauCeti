/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Map

/-!
# The scalar law of a uniform complex phase

`TauCeti.Probability.phaseLaw` is the pushforward of Haar probability on the period-one
additive circle through its first Fourier character, viewed as a measure on `ℂ`.
The instance `TauCeti.Probability.phaseLaw_probability` records its normalization.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti.Probability

/-- The scalar law of a uniform complex phase: the first Fourier character of Haar
probability on the period-one circle. -/
def phaseLaw : Measure ℂ :=
  (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map (AddCircle.fourier 1)

/-- The pushforward formula defining the uniform scalar phase law. -/
theorem phaseLaw_def : phaseLaw =
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map (AddCircle.fourier 1) := (rfl)

/-- The uniform scalar phase law is a probability measure. -/
instance phaseLaw_probability : IsProbabilityMeasure phaseLaw := by
  rw [phaseLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

end TauCeti.Probability
