/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Compact convex inner approximation

For an inner regular measure absolutely continuous with respect to Haar measure, the mass
of a convex set is approximated from below by compact convex subsets of its interior.
This permits measure inequalities proved for compact convex sets to extend to arbitrary
convex sets, including sets which are not Borel measurable.

The null frontier gives the same mass to the interior. Compact inner approximation there,
followed by taking the convex hull, preserves the lower mass bound and stays in the interior.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- A convex set can be approximated in measure from within its interior by compact convex
sets, for every inner regular measure absolutely continuous with respect to Haar measure.
The original convex set need not be Borel measurable. -/
theorem Convex.exists_isCompact_convex_subset_lt_measure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Set E} (hs : Convex ℝ s)
    {ν μ : Measure E} [Measure.IsAddHaarMeasure ν] [Measure.InnerRegular μ] (hμ : μ ≪ ν)
    {r : ℝ≥0∞} (hr : r < μ s) :
    ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ K ⊆ interior s ∧ r < μ K := by
  have hfront : μ (frontier s) = 0 := hμ (hs.addHaar_frontier ν)
  rw [← measure_interior_of_null_frontier hfront] at hr
  obtain ⟨K, hKs, hK, hrK⟩ := isOpen_interior.measurableSet.exists_lt_isCompact hr
  exact ⟨convexHull ℝ K, hK.convexHull, convex_convexHull ℝ K,
    convexHull_min hKs hs.interior, hrK.trans_le (measure_mono (subset_convexHull ℝ K))⟩
