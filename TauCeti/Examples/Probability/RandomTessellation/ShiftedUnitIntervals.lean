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
invariant under the integer translations, so translating it by `x` only moves `U` to `U + x`
modulo `1`, which is again uniform. This is the one-dimensional case of the randomly shifted lattice
tessellation `ℤ^d + U`. Without the random shift the tessellation is not stationary, since its
vertices are the integers.

The unit intervals have only countably many faces, since every face is a cell or an endpoint of
one (`TauCeti.faces_unitIntervalCell_subset`), so their face counting measures are s-finite and
translate measurably. The class in `ℝ / ℤ` of a random variable uniform on `[0, 1)` has the
invariant law of the circle (`TauCeti.map_coe_unitAddCircle_of_map_eq_restrict_Ico`).
-/

public section

open MeasureTheory Set TopologicalSpace Module

namespace TauCeti

attribute [local instance] compactsMeasurableSpace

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
  exact NonemptyCompacts.measurable_map_shift _

/-- The tessellation of the line by unit intervals, translated by a random variable `U`, is a random
tessellation. -/
theorem isRandomTessellation_image_shift_range_unitIntervalCell (hU : Measurable U) :
    IsRandomTessellation P fun ω ↦
      (fun K ↦ NonemptyCompacts.shift (U ω, K)) '' range unitIntervalCell where
  ae_isTessellation := .of_forall fun ω ↦ isTessellation_range_unitIntervalCell.image_shift (U ω)
  ae_isFaceToFace := .of_forall fun ω ↦ isFaceToFace_range_unitIntervalCell.image_shift (U ω)
  measurable_faceMeasure k := (measurable_faceMeasure_image_shift_range_unitIntervalCell k).comp hU

/-- If a random variable `U` is uniform on `[0, 1)`, its class in `ℝ / ℤ` has the invariant law
of the circle. -/
theorem map_coe_unitAddCircle_of_map_eq_restrict_Ico
    (hUlaw : P.map U = volume.restrict (Ico 0 1)) :
    P.map (fun ω ↦ (U ω : UnitAddCircle)) = volume := by
  -- `P.map U` is not a Dirac mass, so `U` is almost everywhere measurable.
  have hU : AEMeasurable U P := Measure.aemeasurable_of_forall_map_ne_dirac fun b h ↦ by
    simpa [hUlaw] using congrArg (fun μ : Measure ℝ ↦ μ {b}) h
  rw [show (fun ω ↦ (U ω : UnitAddCircle)) = (↑) ∘ U from rfl,
    ← AEMeasurable.map_map_of_aemeasurable AddCircle.measurable_mk'.aemeasurable hU, hUlaw,
    restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (UnitAddCircle.measurePreserving_mk 0).map_eq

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
  have hGm : Measurable (hper.lift : UnitAddCircle → ℕ → Measure (NonemptyCompacts ℝ)) :=
    QuotientAddGroup.measurable_from_quotient.2
      (.of_eval measurable_faceMeasure_image_shift_range_unitIntervalCell)
  -- `P.map U` is not a Dirac mass, so `U` is almost everywhere measurable, and its class `c` in
  -- the circle has the invariant law of the circle.
  have hU : AEMeasurable U P := Measure.aemeasurable_of_forall_map_ne_dirac fun b h ↦ by
    simpa [hUlaw] using congrArg (fun μ : Measure ℝ ↦ μ {b}) h
  set c : Ω → UnitAddCircle := fun ω ↦ (U ω : UnitAddCircle) with hc
  have hcm : AEMeasurable c P := AddCircle.measurable_mk'.comp_aemeasurable hU
  have hmap {g : UnitAddCircle → ℕ → Measure (NonemptyCompacts ℝ)} (hg : Measurable g) :
      P.map (g ∘ c) = volume.map g := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hcm,
      map_coe_unitAddCircle_of_map_eq_restrict_Ico hUlaw]
  -- In terms of `c`, translating by `x` is `c ↦ c + x`, which preserves the law of `c`.
  have hleft (x : ℝ) : (fun ω k ↦ faceMeasure k
      ((fun K ↦ NonemptyCompacts.shift (U ω + x, K)) '' range unitIntervalCell)) =
      (hper.lift ∘ (· + (x : UnitAddCircle))) ∘ c := by
    funext ω
    rw [Function.comp_apply, Function.comp_apply, hc, ← QuotientAddGroup.mk_add, hper.lift_coe]
  have hright : (fun ω k ↦ faceMeasure k
      ((fun K ↦ NonemptyCompacts.shift (U ω, K)) '' range unitIntervalCell)) = hper.lift ∘ c := by
    funext ω
    rw [Function.comp_apply, hc, hper.lift_coe]
  refine isStationaryTessellation_iff.2 fun x ↦ ?_
  simp only [himage]
  calc _ = volume.map (hper.lift ∘ (· + (x : UnitAddCircle))) := by
        rw [hleft]; exact hmap (hGm.comp (measurable_add_const _))
    _ = (volume.map (· + (x : UnitAddCircle))).map hper.lift :=
        (Measure.map_map hGm (measurable_add_const _)).symm
    _ = volume.map hper.lift := by rw [(measurePreserving_add_right volume _).map_eq]
    _ = _ := by rw [hright]; exact (hmap hGm).symm

end TauCeti
