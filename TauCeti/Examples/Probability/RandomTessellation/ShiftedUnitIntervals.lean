/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Examples.Geometry.Convex.Tessellation.UnitIntervals
public import TauCeti.Probability.RandomTessellation.Basic

import TauCeti.MeasureTheory.Measure.Count.Basic

/-!
# Examples: the randomly shifted tessellation of the line by unit intervals

The unit intervals `[n, n + 1]`, `n ∈ ℤ`, form a face-to-face tessellation of `ℝ`
(`TauCeti.isTessellation_range_unitIntervalCell`). Translating it by a random variable `U` gives a
random tessellation (`TauCeti.isRandomTessellation_image_shift_range_unitIntervalCell`), which is
stationary when `U` is uniform on `[0, 1)`
(`TauCeti.isStationaryTessellation_image_shift_range_unitIntervalCell`): the tessellation is
invariant under the integer translations, so translating it by `x` only moves `U` to `U + x`
modulo `1`, which is again uniform. This is the one-dimensional case of the randomly shifted lattice
tessellation `ℤ^d + U`. Without the random shift the tessellation is not stationary, since its
vertices are the integers.

The unit intervals have only countably many faces, the cells and their endpoints
(`TauCeti.faces_unitIntervalCell_subset`), so their face counting measures are s-finite and
translate measurably.
-/

public section

open MeasureTheory Set TopologicalSpace Module

namespace TauCeti

attribute [local instance] compactsMeasurableSpace

/-- Translating the unit intervals by an integer permutes them. -/
theorem image_shift_intCast_range_unitIntervalCell (n : ℤ) :
    (fun K ↦ NonemptyCompacts.shift ((n : ℝ), K)) '' range unitIntervalCell =
      range unitIntervalCell := by
  have h : (fun K ↦ NonemptyCompacts.shift ((n : ℝ), K)) ∘ unitIntervalCell =
      unitIntervalCell ∘ (· + n) := by
    funext m
    refine NonemptyCompacts.ext ?_
    simp only [Function.comp_apply, NonemptyCompacts.coe_shift, coe_unitIntervalCell,
      image_add_const_Icc, Int.cast_add]
    ring_nf
  rw [← range_comp, h, (add_right_surjective n).range_comp]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}

/-- The face counting measures of the unit intervals translated by `u` depend measurably on `u`. -/
theorem measurable_faceMeasure_image_shift_range_unitIntervalCell (k : ℕ) :
    Measurable fun u : ℝ ↦
      faceMeasure k ((fun K ↦ NonemptyCompacts.shift (u, K)) '' range unitIntervalCell) := by
  have : SFinite (faceMeasure k (range unitIntervalCell)) := by
    have := borelSpace_nonemptyCompacts ℝ
    rw [faceMeasure_def]
    exact Measure.sFinite_count_restrict (countable_tessFaces_range_unitIntervalCell k)
  simp only [faceMeasure_image_shift]
  exact measurable_map_shift _

/-- The tessellation of the line by unit intervals, translated by a random variable `U`, is a random
tessellation. -/
theorem isRandomTessellation_image_shift_range_unitIntervalCell (hU : Measurable U) :
    IsRandomTessellation P fun ω ↦
      (fun K ↦ NonemptyCompacts.shift (U ω, K)) '' range unitIntervalCell where
  ae_isTessellation := .of_forall fun ω ↦ isTessellation_range_unitIntervalCell.image_shift (U ω)
  ae_isFaceToFace := .of_forall fun ω ↦ isFaceToFace_range_unitIntervalCell.image_shift (U ω)
  measurable_faceMeasure k := (measurable_faceMeasure_image_shift_range_unitIntervalCell k).comp hU

/-- **The randomly shifted unit intervals are stationary.** The tessellation of the line by unit
intervals, translated by a random variable `U` uniform on `[0, 1)`, is a stationary random
tessellation. -/
theorem isStationaryTessellation_image_shift_range_unitIntervalCell
    (hUlaw : P.map U = volume.restrict (Ico 0 1)) :
    IsStationaryTessellation P fun ω ↦
      (fun K ↦ NonemptyCompacts.shift (U ω, K)) '' range unitIntervalCell := by
  -- The joint face counting measure `F u` of the unit intervals translated by `u` has period `1`,
  -- so it factors through the circle `ℝ / ℤ`.
  set F : ℝ → ℕ → Measure (NonemptyCompacts ℝ) := fun u k ↦
    faceMeasure k ((fun K ↦ NonemptyCompacts.shift (u, K)) '' range unitIntervalCell) with hF
  have himage (x u : ℝ) : (fun K ↦ NonemptyCompacts.shift (x, K)) ''
      ((fun K ↦ NonemptyCompacts.shift (u, K)) '' range unitIntervalCell) =
      (fun K ↦ NonemptyCompacts.shift (u + x, K)) '' range unitIntervalCell := by
    simp only [image_image, NonemptyCompacts.shift_shift]
  have hper : Function.Periodic F 1 := fun u ↦ by
    have h1 := image_shift_intCast_range_unitIntervalCell 1
    rw [Int.cast_one] at h1
    simp only [hF, add_comm u 1, ← himage u 1, h1]
  have hFm : Measurable F :=
    .of_eval measurable_faceMeasure_image_shift_range_unitIntervalCell
  have hGm : Measurable (hper.lift : UnitAddCircle → ℕ → Measure (NonemptyCompacts ℝ)) :=
    QuotientAddGroup.measurable_from_quotient.2 hFm
  -- The class of `U` in `ℝ / ℤ` has the invariant law of the circle.
  have hU : AEMeasurable U P := by
    -- Otherwise `P.map U` is `0` or a Dirac mass, neither of which is uniform on `[0, 1)`.
    by_contra h
    rcases eq_or_ne P 0 with rfl | hP
    · simpa using congrArg (fun μ : Measure ℝ ↦ μ (Ico 0 1)) hUlaw
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero h hP] at hUlaw
      simpa using congrArg (fun μ : Measure ℝ ↦ μ {Classical.ofNonempty}) hUlaw
  have hUc : AEMeasurable (fun ω ↦ (U ω : UnitAddCircle)) P :=
    AddCircle.measurable_mk'.comp_aemeasurable hU
  have hlaw : P.map (fun ω ↦ (U ω : UnitAddCircle)) = volume := by
    rw [show (fun ω ↦ (U ω : UnitAddCircle)) = (↑) ∘ U from rfl,
      ← AEMeasurable.map_map_of_aemeasurable AddCircle.measurable_mk'.aemeasurable hU, hUlaw,
      restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using (UnitAddCircle.measurePreserving_mk 0).map_eq
  -- In terms of the class `c` of `U` in the circle, translating by `x` is `c ↦ c + x`.
  have hleft (x : ℝ) : (fun ω k ↦ faceMeasure k
      ((fun K ↦ NonemptyCompacts.shift (U ω + x, K)) '' range unitIntervalCell)) =
      (hper.lift ∘ (· + (x : UnitAddCircle))) ∘ fun ω ↦ (U ω : UnitAddCircle) := by
    funext ω
    rw [Function.comp_apply, Function.comp_apply, ← QuotientAddGroup.mk_add, hper.lift_coe]
  have hright : (fun ω k ↦ faceMeasure k
      ((fun K ↦ NonemptyCompacts.shift (U ω, K)) '' range unitIntervalCell)) =
      hper.lift ∘ fun ω ↦ (U ω : UnitAddCircle) := by
    funext ω
    rw [Function.comp_apply, hper.lift_coe]
  refine isStationaryTessellation_iff.2 fun x ↦ ?_
  simp only [himage]
  rw [hleft, hright,
    ← AEMeasurable.map_map_of_aemeasurable (hGm.comp (measurable_add_const _)).aemeasurable hUc,
    ← Measure.map_map hGm (measurable_add_const _), hlaw, (measurePreserving_add_right _ _).map_eq,
    ← AEMeasurable.map_map_of_aemeasurable hGm.aemeasurable hUc, hlaw]

end TauCeti
