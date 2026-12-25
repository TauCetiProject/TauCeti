/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Examples.Geometry.Convex.Tessellation.UnitIntervals
public import TauCeti.Probability.RandomTessellation.Basic

import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.Count.Basic

/-!
# Examples: the randomly shifted tessellation of the line by unit intervals

The unit intervals `[n, n + 1]`, `n ∈ ℤ`, form a face-to-face tessellation of `ℝ`
(`TauCeti.isTessellation_range_unitIntervalCell`). Translating it by a random variable `U` gives a
random tessellation (`TauCeti.isRandomTessellation_image_shift_range_unitIntervalCell`), which is
stationary when `U` is uniform on `[0, 1)`
(`TauCeti.isStationaryTessellation_image_shift_range_unitIntervalCell`): the tessellation is
invariant under the integer translations and `[0, 1)` agrees with the fundamental domain `(0, 1]`
of the integers up to a Lebesgue-null set, so Lebesgue measure has the same restriction to both and
this is an instance of
`TauCeti.isStationaryTessellation_image_shift_of_isAddFundamentalDomain`. This is the
one-dimensional case of the randomly shifted lattice tessellation `ℤ^d + U`. Without the random
shift the tessellation is not stationary, since its vertices are the integers.

The unit intervals have only countably many faces, since every face is a cell or an endpoint of
one (`TauCeti.faces_unitIntervalCell_subset`), so their face counting measures are s-finite
(`TauCeti.sFinite_faceMeasure_range_unitIntervalCell`).
-/

public section

open MeasureTheory Set TopologicalSpace Module

namespace TauCeti

attribute [local instance] compactsMeasurableSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}

/-- The face counting measures of the unit intervals are s-finite: the unit intervals have only
countably many faces. -/
theorem sFinite_faceMeasure_range_unitIntervalCell (k : ℕ) :
    SFinite (faceMeasure k (range unitIntervalCell)) := by
  have := borelSpace_nonemptyCompacts ℝ
  rw [faceMeasure_def]
  exact Measure.sFinite_count_restrict (countable_tessFaces_range_unitIntervalCell k)

/-- The tessellation of the line by unit intervals, translated by a random variable `U`, is a random
tessellation. -/
theorem isRandomTessellation_image_shift_range_unitIntervalCell (hU : Measurable U) :
    IsRandomTessellation P fun ω ↦
      (fun K ↦ NonemptyCompacts.shift (U ω, K)) '' range unitIntervalCell :=
  have := sFinite_faceMeasure_range_unitIntervalCell
  isRandomTessellation_image_shift_const isTessellation_range_unitIntervalCell
    isFaceToFace_range_unitIntervalCell hU

/-- **The randomly shifted unit intervals are stationary.** The tessellation of the line by unit
intervals, translated by `U` with law uniform on `[0, 1)`, is stationary. When `U` is measurable, it
is also a random tessellation, by
`TauCeti.isRandomTessellation_image_shift_range_unitIntervalCell`. -/
theorem isStationaryTessellation_image_shift_range_unitIntervalCell
    (hUlaw : P.map U = volume.restrict (Ico 0 1)) :
    IsStationaryTessellation P fun ω ↦
      (fun K ↦ NonemptyCompacts.shift (U ω, K)) '' range unitIntervalCell := by
  have := sFinite_faceMeasure_range_unitIntervalCell
  -- `P.map U` is not a Dirac mass, so `U` is almost everywhere measurable.
  have hU : AEMeasurable U P := Measure.aemeasurable_of_forall_map_ne_dirac fun b h ↦ by
    simpa [hUlaw] using congrArg (fun μ : Measure ℝ ↦ μ {b}) h
  refine isStationaryTessellation_image_shift_of_isAddFundamentalDomain
    (isAddFundamentalDomain_Ioc one_pos 0) (fun v hv ↦ ?_) hU
    (by rw [hUlaw, restrict_Ico_eq_restrict_Ioc, zero_add])
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hv
  simpa only [zsmul_one] using image_shift_intCast_range_unitIntervalCell n

end TauCeti
