/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Capacity.Basic
public import TauCeti.MeasureTheory.Constructions.Polish.Capacitability

/-!
# Topological Choquet capacities as capacities for the closed sets

On a topological space, the Choquet capacities (`TauCeti.IsChoquetCapacity`) are the capacities for
the paving of closed sets (`TauCeti.Capacity`). This file gives both directions.

## Main definitions

* `TauCeti.IsChoquetCapacity.toCapacity`: a topological Choquet capacity, as a capacity for the
  paving of closed sets.

## Main statements

* `TauCeti.Capacity.isChoquetCapacity`: a capacity for the paving of closed sets is a topological
  Choquet capacity.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {𝓧 : Type*} [TopologicalSpace 𝓧] {I : Set 𝓧 → ℝ≥0∞}

/-- A topological Choquet capacity, as a capacity for the paving of closed sets. -/
def IsChoquetCapacity.toCapacity (hI : IsChoquetCapacity I) :
    Capacity {s : Set 𝓧 | IsClosed s} where
  capacityOf := I
  mono' _ _ hst := hI.mono hst
  capacityOf_iUnion f hf := hI.iUnion_eq f hf
  capacityOf_iInter f hf hfp := hI.iInter_isClosed_eq f hfp hf

/-- The capacity of a topological Choquet capacity `I` is `I`. -/
@[simp]
theorem IsChoquetCapacity.toCapacity_apply (hI : IsChoquetCapacity I) (s : Set 𝓧) :
    hI.toCapacity s = I s := (rfl)

/-- A capacity for the paving of closed sets is a topological Choquet capacity. -/
theorem Capacity.isChoquetCapacity (m : Capacity {s : Set 𝓧 | IsClosed s}) :
    IsChoquetCapacity m where
  mono := m.mono
  iUnion_eq _ hA := m.map_iUnion hA
  iInter_isClosed_eq _ hF hF_anti := m.map_iInter hF_anti hF

end TauCeti
