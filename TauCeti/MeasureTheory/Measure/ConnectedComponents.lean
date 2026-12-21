/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.ConnectedComponents

/-!
# The measure of an open set is the sum over its components

In a separable locally connected space, an open set `s` has countably many connected components,
each open, so every Borel measure of `s` is the sum of the measures of its components
(`IsOpen.measure_eq_tsum_carrierIn`).
-/

public section

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
  [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X}

/-- In a separable locally connected space, the measure of an open set is the sum of the measures
of its connected components. -/
theorem IsOpen.measure_eq_tsum_carrierIn (hs : IsOpen s) (μ : Measure X) :
    μ s = ∑' c : ConnectedComponents s, μ c.carrierIn := by
  have := hs.countable_connectedComponents
  conv_lhs => rw [← ConnectedComponents.iUnion_carrierIn (s := s)]
  exact measure_iUnion ConnectedComponents.pairwise_disjoint_carrierIn fun c =>
    (hs.isOpen_carrierIn c).measurableSet
