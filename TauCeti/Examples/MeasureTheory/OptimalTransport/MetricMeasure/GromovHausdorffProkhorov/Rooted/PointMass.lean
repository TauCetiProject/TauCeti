/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Separation
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence
import TauCeti.Topology.UnitInterval.Isometry

/-!
# Rooted intervals with a point mass

On the unit interval with its mass at `0`, the rooted distance separates the two endpoints as roots,
although the two unrooted spaces are equal. So a correspondence and a coupling of the measures bound
the rooted distance only if the correspondence contains the pair of roots. The rooted distance
vanishes between two intervals whose roots and masses are both exchanged by the reflection. From an
interval of length `4`, with root and mass at one end, to a point, the rooted distance exceeds the
unrooted one: placing the point at the middle of the interval lowers the Hausdorff term but
separates the roots.
-/

open MeasureTheory Set Metric TauCeti
open scoped ENNReal unitInterval

/-- With the mass at `0`, rooting the unit interval at `0` or at `1` gives the same measured space,
and two rooted spaces at positive distance at most `1`. The diagonal is a correspondence of
distortion `0`, and the diagonal coupling gives no mass to its complement. So the bound
`TauCeti.rootedGHPEDist_le_of_isCorrespondence` fails without the hypothesis that the correspondence
contains the pair of roots. -/
example :
    (IsCorrespondence (diagonal I) ∧ distortion (diagonal I) = 0 ∧
      (Measure.dirac (0 : I)).diagonalCoupling (diagonal I)ᶜ = 0) ∧
      ghpEDist (Measure.dirac (0 : I)) (.dirac (0 : I)) = 0 ∧
      0 < rootedGHPEDist (Measure.dirac (0 : I)) (.dirac (0 : I)) 0 1 ∧
      rootedGHPEDist (Measure.dirac (0 : I)) (.dirac (0 : I)) 0 1 ≤ 1 := by
  refine ⟨⟨by simp [isCorrespondence_iff], distortion_diagonal, ?_⟩, ghpEDist_self _,
    pos_iff_ne_zero.2 fun h ↦ ?_, ?_⟩
  · rw [Measure.diagonalCoupling_apply _ measurableSet_diagonal.compl]
    simp
  · obtain ⟨e, he, h01⟩ := rootedGHPEDist_eq_zero_iff.1 h
    have hmap := he.map_eq
    rw [Measure.map_dirac, h01, dirac_eq_dirac_iff] at hmap
    exact one_ne_zero hmap
  · refine (rootedGHPEDist_le_edist_add_levyProkhorovEDist _ _ _ _).trans ?_
    simp [edist_dist, Subtype.dist_eq]

/-- The reflection of the unit interval exchanges the two rooted intervals whose mass is at the end
opposite to the root, so they are at rooted distance `0`. The root lies outside the support in
both. -/
example :
    rootedGHPEDist (Measure.dirac (1 : I)) (.dirac (0 : I)) 0 1 = 0 ∧
      (0 : I) ∉ (Measure.dirac (1 : I)).support ∧ (1 : I) ∉ (Measure.dirac (0 : I)).support := by
  refine ⟨rootedGHPEDist_eq_zero_iff.2 ⟨unitInterval.symmIsometryEquiv,
    ⟨unitInterval.symmIsometryEquiv.continuous.measurable, ?_⟩, ?_⟩, ?_, ?_⟩ <;>
  simp [Measure.map_dirac]

/-- The interval `[0, 4]`, rooted at `0` and with its mass there, is at rooted distance `4` from a
point, although the unrooted distance is at most `3`. -/
example :
    let r : Icc (0 : ℝ) 4 := ⟨0, by norm_num⟩
    rootedGHPEDist (Measure.dirac ()) (.dirac r) () r = 4 ∧
      ghpEDist (Measure.dirac ()) (Measure.dirac r) ≤ 3 := by
  intro r
  constructor
  · rw [rootedGHPEDist_dirac_dirac_of_subsingleton]
    refine le_antisymm (iSup_le fun y ↦ ?_) (le_iSup_of_le ⟨4, by norm_num⟩ ?_)
    · rw [Subtype.edist_eq, edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      simpa [r, abs_of_nonneg y.property.1] using y.property.2
    · rw [Subtype.edist_eq, edist_dist, Real.dist_eq]
      norm_num [r]
  · -- Place the point at the midpoint `2`.
    have hT : Isometry fun _ : Unit ↦ (2 : ℝ) := isometry_subsingleton
    refine (ghpEDist_le_of_isometry hT isometry_subtypeVal measurable_const.aemeasurable
      measurable_subtypeVal.aemeasurable).trans ?_
    have hH : hausdorffEDist (range fun _ : Unit ↦ (2 : ℝ))
        (range ((↑) : Icc (0 : ℝ) 4 → ℝ)) ≤ 2 := by
      have h (y : Icc (0 : ℝ) 4) : edist (2 : ℝ) y ≤ 2 := by
        rw [edist_dist, Real.dist_eq]
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [ENNReal.toReal_ofNat, abs_le]
        constructor <;> linarith [y.property.1, y.property.2]
      refine hausdorffEDist_le_of_mem_edist ?_ ?_
      · rintro _ ⟨-, rfl⟩
        exact ⟨r, mem_range_self r, h r⟩
      · rintro _ ⟨y, rfl⟩
        exact ⟨2, mem_range_self (), edist_comm (2 : ℝ) y ▸ h y⟩
    have hLP : levyProkhorovEDist ((Measure.dirac ()).map fun _ : Unit ↦ (2 : ℝ))
        ((Measure.dirac r).map (↑)) ≤ 1 := by
      simpa using levyProkhorovEDist_le_max_measure_univ
        ((Measure.dirac ()).map fun _ : Unit ↦ (2 : ℝ)) ((Measure.dirac r).map (↑))
    exact (add_le_add hH hLP).trans_eq (by norm_num)
