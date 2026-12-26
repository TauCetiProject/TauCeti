/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Estimates
import TauCeti.Topology.UnitInterval.Isometry

/-!
# Examples for the rooted estimates

On the unit interval, the identity and the reflection are two parametrizations by Lebesgue measure
that induce the same distances, so the parametrization bound gives distance `0` between the
intervals rooted at their two ends. For the inclusion of a point as the root of the interval, with
unit masses at the roots, the bound for approximate isometries is attained: only its density term is
nonzero.
-/

open MeasureTheory Set Metric TauCeti
open scoped ENNReal unitInterval

/-- The unit intervals with Lebesgue measure rooted at `0` and at `1` are at rooted distance `0`, by
the parametrization bound for the identity and the reflection. -/
example : rootedGHPEDist (volume : Measure I) (volume : Measure I) 0 1 = 0 := by
  have h := (aemeasurable_id (μ := (volume : Measure I))).rootedGHPEDist_map_le_of_denseRange
    (η := 0) unitInterval.measurable_symm.aemeasurable denseRange_id
    unitInterval.symm_involutive.surjective.denseRange
    (by simp [unitInterval.isometry_symm.dist_eq]) 0
  simpa [unitInterval.measurePreserving_symm.map_eq] using h

/-- The bound for approximate isometries is attained when `δ = ρ = 0`. The constant
map `0` from a point to the unit interval with its mass at `0` is an isometric embedding with a
`1`-dense range, and the distance of the two spaces rooted at the point and at `0` is exactly
`1`. -/
example : rootedGHPEDist (Measure.dirac ()) (.dirac (0 : I)) () 0 = 1 := by
  have h1 (y : I) : edist y (0 : I) ≤ 1 := by
    rw [edist_dist, ENNReal.ofReal_le_one]
    exact Real.dist_le_of_mem_Icc_01 y.property (0 : I).property
  refine le_antisymm ?_ ?_
  · have h := (measurable_const (a := (0 : I))).aemeasurable (μ := Measure.dirac ())
      |>.rootedGHPEDist_le_of_approx (ν := .dirac 0) (δ := 0) (r := 1) (ρ := 0) (by simp)
        (fun y ↦ by simpa using h1 y) (by simp) ()
    simpa using h
  · rw [rootedGHPEDist_dirac_dirac_of_subsingleton]
    refine le_iSup_of_le 1 ?_
    simp [edist_dist, Subtype.dist_eq]
