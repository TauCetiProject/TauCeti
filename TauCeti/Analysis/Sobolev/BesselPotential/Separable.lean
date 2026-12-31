/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Bessel-potential spaces are second countable

For `1 ≤ p < ∞` and a separable coefficient space, the Bessel-potential space `H^{s,p}(E, F)` is
isometric to `Lᵖ(E, F)`, which is separable. So it is second countable.
-/

public section

open MeasureTheory
open scoped BesselPotentialSpace ENNReal

namespace TauCeti.BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Bessel-potential space `H^{s,p}(E, F)` is second countable for `p < ∞` and separable
coefficients `F`. -/
instance secondCountableTopology [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
    [Fact (p ≠ ∞)] :
    SecondCountableTopology H^{s, p}(E, F) :=
  (BesselPotentialSpace.toLpₗᵢ E F s p).toHomeomorph.secondCountableTopology

end TauCeti.BesselPotentialSpace
