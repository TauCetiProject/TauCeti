/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ConullFlow.Basic
public import TauCeti.Dynamics.Ergodic.SuspensionFlow.Measure

/-!
# The suspension flow as a conull flow

The suspension flow of an automorphism `T` under a roof `r` is defined on the whole suspension
space, and preserves the suspension measure of an s-finite measure preserved by `T`. So it is a
conull flow whose carrier is the whole space (`TauCeti.ConullFlow.suspension`), and the results on
conull flows apply to it.
-/

public section

open MeasureTheory

namespace TauCeti

namespace ConullFlow

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {r : X → ℝ} {μ : Measure X} [SFinite μ]

/-- The suspension flow of `T` under the roof `r`, as a conull flow for the suspension measure of an
s-finite measure `μ` preserved by `T`. Its carrier is the whole suspension space. -/
noncomputable def suspension (h : IsSuspensionRoof T r) (hT : MeasurePreserving T μ μ) :
    ConullFlow (suspensionMeasure h μ) :=
  have := vaddInvariantMeasure_suspensionMeasure h hT
  ofVAdd _

variable (h : IsSuspensionRoof T r) (hT : MeasurePreserving T μ μ)

@[simp]
theorem carrier_suspension : (suspension h hT).carrier = Set.univ :=
  have := vaddInvariantMeasure_suspensionMeasure h hT
  carrier_ofVAdd

@[simp]
theorem timeMap_suspension (t : ℝ) (q : SuspensionSpace h) :
    (suspension h hT).timeMap t q = t +ᵥ q :=
  have := vaddInvariantMeasure_suspensionMeasure h hT
  timeMap_ofVAdd t q

end ConullFlow

end TauCeti
