/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Open sets meet the sets containing almost all of their points

For a measure positive on nonempty open sets, a nonempty open set `O` meets every set `Ω` which
contains almost every point of `O`, that is, for which `O \ Ω` is null
(`IsOpen.inter_nonempty_of_measure_sdiff_eq_zero`). For instance, a nonempty open subset of `U`
meets every subset of `U` of full measure in `U`, such as the complement of finitely many points
in the plane.
-/

public section

open MeasureTheory Set

/-- **A nonempty open set meets every set containing almost all of its points**, for a measure
positive on nonempty open sets: if `O \ Ω` is null, then `O ∩ Ω` is nonempty. -/
theorem IsOpen.inter_nonempty_of_measure_sdiff_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] {O Ω : Set X} (hO : IsOpen O)
    (hOne : O.Nonempty) (hOΩ : μ (O \ Ω) = 0) : (O ∩ Ω).Nonempty := by
  rw [← not_disjoint_iff_nonempty_inter]
  exact fun hd ↦ hOne.ne_empty (hO.eq_empty_of_measure_zero (by rwa [hd.sdiff_eq_left] at hOΩ))
