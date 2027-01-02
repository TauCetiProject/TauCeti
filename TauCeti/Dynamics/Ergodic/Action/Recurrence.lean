/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Conservative

/-!
# Recurrence inside a prescribed measurable set

At a point where the orbit map is open, returns to neighborhoods of the point
lift to elements of the monoid near its identity. The conservative map need not
come from the action.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory.Conservative

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {ν : Measure Y} {T : Y → Y}

/-- Let `T` be conservative, and let `Q` be a null-measurable set which is second countable in the
subspace topology, in a space whose open sets are measurable. For almost every `y ∈ Q` with an open
orbit map, each neighborhood `V` of the identity gives infinitely many returns to `Q` of the form
`g • y` with `g ∈ V`. -/
theorem ae_frequently_smul_return (G : Type*) [Monoid G] [TopologicalSpace G]
    [MulAction G Y]
    (hT : Conservative T ν) {Q : Set Y} [SecondCountableTopology Q]
    (hQ : NullMeasurableSet Q ν) :
    ∀ᵐ y ∂ν, y ∈ Q → IsOpenMap (fun g : G ↦ g • y) → ∀ V ∈ 𝓝 (1 : G),
      ∃ᶠ n in atTop, T^[n] y ∈ Q ∧ ∃ g ∈ V, g • y = T^[n] y := by
  filter_upwards [hT.ae_frequently_mem_inter hQ] with y hy hyQ ho V hV
  have hm := ho.image_mem_nhds hV
  rw [one_smul] at hm
  exact hy hyQ _ hm

end MeasureTheory.Conservative
