/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.LocallyClosed

/-!
# Measurable images of locally closed sets

The source is second countable and locally compact. Its locally closed
subsets are σ-compact, so their continuous images in a Hausdorff space
are measurable if the open sets are measurable.
-/

public section

/-- The image of a locally closed set under a continuous map is measurable. -/
theorem Continuous.measurableSet_image_of_isLocallyClosed {G X : Type*}
    [TopologicalSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {π : G → X} (hπ : Continuous π) {s : Set G} (hs : IsLocallyClosed s) :
    MeasurableSet (π '' s) := by
  have := hs.locallyCompactSpace
  have hsc : IsSigmaCompact s := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  exact (hsc.image hπ).measurableSet
