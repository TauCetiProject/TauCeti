/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# The measure of a finite union of closed balls

For a measure in which closed balls of radius `R` have finite measure, the union
`U_x = ⋃_{η ∈ x} B(η, R)` of the closed balls about the points of a finite set `x` has finite
measure, and adding a point `ξ` to `x` adds to `μ(U_x)` the measure of the part of `B(ξ, R)` not
yet covered. These are the volume computations behind the Widom–Rowlinson energy and the
area-interaction process.

## Main results

* `MeasureTheory.measure_biUnion_closedBall_ne_top`: `μ(U_x) < ∞`.
* `MeasureTheory.toReal_measure_biUnion_insert_closedBall`:
  `μ(U_{x ∪ {ξ}}) = μ(U_x) + μ(B(ξ, R) \ U_x)`, as real numbers.
-/

public section

open Metric
open scoped ENNReal

namespace MeasureTheory

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] {μ : Measure S} {R : ℝ}

/-- If closed balls of radius `R` have finite measure, so has the union of the closed balls of
radius `R` about the points of a finite set. -/
theorem measure_biUnion_closedBall_ne_top (hR : ∀ ξ, μ (closedBall ξ R) ≠ ∞) (x : Finset S) :
    μ (⋃ η ∈ x, closedBall η R) ≠ ∞ :=
  measure_biUnion_ne_top x.finite_toSet fun η _ ↦ hR η

/-- If closed balls of radius `R` have finite measure, adding a point `ξ` to a finite set `x`
adds to the measure of the union `U_x` of the closed balls of radius `R` about the points of `x`
the measure of the part of `B(ξ, R)` outside `U_x`. -/
theorem toReal_measure_biUnion_insert_closedBall [OpensMeasurableSpace S] [DecidableEq S]
    (hR : ∀ ξ, μ (closedBall ξ R) ≠ ∞) (x : Finset S) (ξ : S) :
    (μ (⋃ η ∈ insert ξ x, closedBall η R)).toReal =
      (μ (⋃ η ∈ x, closedBall η R)).toReal +
        (μ (closedBall ξ R \ ⋃ η ∈ x, closedBall η R)).toReal := by
  rw [Finset.set_biUnion_insert, Set.union_comm, ← measure_add_sdiff
    (x.measurableSet_biUnion fun _ _ ↦ measurableSet_closedBall).nullMeasurableSet,
    ENNReal.toReal_add (measure_biUnion_closedBall_ne_top hR x)
      (measure_ne_top_of_subset Set.sdiff_subset (hR ξ))]

end MeasureTheory
