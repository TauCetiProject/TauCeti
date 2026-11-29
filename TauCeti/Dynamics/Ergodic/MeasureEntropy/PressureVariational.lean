/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure
import TauCeti.Dynamics.Ergodic.MeasureEntropy.PressureUpper

/-!
# The variational principle for map pressure

The topological pressure of a continuous map on a compact metric space is the supremum of
the extended free energies of its invariant probabilities. For the zero potential this
gives the corresponding variational principle for topological entropy.
-/

public section

open Dynamics MeasureTheory Set

namespace TauCeti

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The variational principle for pressure of a continuous map on a compact metric space. -/
theorem topologicalPressure_eq_iSup_measureEntropy_add_integral {T : X → X} {F : X → ℝ}
    (hT : Continuous T) (hF : Continuous F) :
    topologicalPressure T F = ⨆ ν ∈ invariantProbabilities T,
      (measureEntropy (ν : Measure X) T : EReal) + (∫ x, F x ∂(ν : Measure X)) := by
  refine le_antisymm (topologicalPressure_le_iSup_measureEntropy_add_integral hT hF) ?_
  exact iSup₂_le fun ν hν ↦
    measureEntropy_add_integral_le_topologicalPressure (mem_invariantProbabilities.1 hν) hT hF

/-- The topological entropy of a continuous map on a compact metric space is the supremum
of the measure entropies of its invariant probabilities. -/
theorem coverEntropy_eq_iSup_measureEntropy {T : X → X} (hT : Continuous T) :
    coverEntropy T univ =
      ⨆ ν ∈ invariantProbabilities T, (measureEntropy (ν : Measure X) T : EReal) := by
  simpa using
    (topologicalPressure_eq_iSup_measureEntropy_add_integral (F := 0) hT continuous_const)

end TauCeti
