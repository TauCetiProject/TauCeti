/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The law with a real-valued density

For a real-valued function `p` the measure `densityLaw ν p` is `ν.withDensity (ENNReal.ofReal ∘ p)`.
It is the probability law with density `p` when `p` is nonnegative almost everywhere and has
integral one. The definition is a reducible abbreviation: the lemmas on
`ν.withDensity fun x ↦ ENNReal.ofReal (p x)` in `TauCeti.MeasureTheory.Integral.Bochner.WithDensity`
(integrals, integrability, masses of sets) apply to it as they stand.

In particular, see `TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {E : Type*} [MeasurableSpace E]

/-- The measure with real-valued density `p` with respect to `ν`. Where `p` is negative the density
is `0`. -/
noncomputable abbrev densityLaw (ν : Measure E) (p : E → ℝ) : Measure E :=
  ν.withDensity fun x ↦ ENNReal.ofReal (p x)

end TauCeti
