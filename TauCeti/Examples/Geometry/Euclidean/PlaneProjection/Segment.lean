/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import TauCeti.Analysis.Normed.Lp.PiLp.Dist
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Geometry.Euclidean.PlaneProjection.AveragingConstant
import TauCeti.Geometry.Euclidean.PlaneProjection.Capacity
import TauCeti.Geometry.Euclidean.PlaneProjection.Dimension
import TauCeti.MeasureTheory.Measure.Hausdorff.Capacity

/-!
# The unit segment and the projection theorems

The unit segment `[0, 1] × {0}` of the first axis of the Euclidean plane has nonzero `s`-capacity
exactly when `s < 1`, and its projection in the direction `θ` is the interval between `0` and
`cos θ`. It shows what the projection theorems do not say:

* Kaufman's theorem for `1/2`-capacities holds for almost every direction, but not for every one:
  the projection in the direction `π / 2` is a point, of `1/2`-capacity `0`.
* Marstrand's projection theorem: the projections have dimension `1` exactly in the directions
  with `cos θ ≠ 0`.
* The converse of Kaufman's theorem for length fails: the segment has `1`-capacity `0`, yet its
  projections have positive length in every direction with `cos θ ≠ 0`.
* No bound of the Favard length by a multiple of the `1`-capacity holds, the reverse of Mattila's
  bound `π ^ 2 · capacity 1 A ≤ ∫⁻ θ in Ico 0 π, volume (planeLineProj θ '' A)`: the Favard length
  of the segment is `∫₀^π |cos θ| dθ = 2`, while its `1`-capacity is `0`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real

namespace TauCeti

/-- The unit segment `[0, 1] × {0}` of the first axis of the Euclidean plane. -/
noncomputable def planeUnitSegment : Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.single 0 '' Icc 0 1

/-- The unit segment is the segment from the origin to the first basis vector of the plane. -/
theorem planeUnitSegment_eq_segment :
    planeUnitSegment = segment ℝ 0 (EuclideanSpace.single 0 1) := by
  rw [planeUnitSegment, segment_eq_image]
  refine image_congr fun t _ => ?_
  ext i
  simp

/-- The unit segment is compact. -/
theorem isCompact_planeUnitSegment : IsCompact planeUnitSegment :=
  isCompact_Icc.image (PiLp.isometry_single 2 (fun _ => ℝ) 0).continuous

/-- The unit segment has Hausdorff dimension `1`. -/
theorem dimH_planeUnitSegment : dimH planeUnitSegment = 1 := by
  rw [planeUnitSegment, (PiLp.isometry_single 2 (fun _ => ℝ) 0).dimH_image,
    Real.dimH_of_nonempty_interior (by simp)]
  simp

/-- The unit segment has nonzero `s`-capacity exactly when `s < 1`. -/
theorem capacity_planeUnitSegment_ne_zero_iff {s : ℝ} :
    capacity s planeUnitSegment ≠ 0 ↔ s < 1 := by
  rw [planeUnitSegment, (PiLp.isometry_single 2 (fun _ => ℝ) 0).capacity_image
    (PiLp.isometry_single 2 (fun _ => ℝ) 0).isClosedEmbedding.measurableEmbedding]
  simpa using capacity_ne_zero_iff_of_nonempty_interior (A := Icc (0 : ℝ) 1) (by simp) (s := s)

/-- The projection of the unit segment in the direction `θ` is the interval between `0` and
`cos θ`. -/
theorem image_planeLineProj_planeUnitSegment (θ : ℝ) :
    planeLineProj θ '' planeUnitSegment = uIcc 0 (Real.cos θ) := by
  rw [planeUnitSegment, image_image, ← segment_eq_uIcc, segment_eq_image]
  simp [planeLineProj_apply, mul_comm]

/-- The projection of the unit segment in the direction `θ` has length `|cos θ|`. -/
theorem volume_image_planeLineProj_planeUnitSegment (θ : ℝ) :
    volume (planeLineProj θ '' planeUnitSegment) = ENNReal.ofReal |Real.cos θ| := by
  rw [image_planeLineProj_planeUnitSegment, Real.volume_interval, sub_zero]

/-- The unit segment has positive `1/2`-capacity, but its projection in the direction `π / 2` is a
point, of `1/2`-capacity `0`: Kaufman's theorem for capacities may fail in some directions. -/
example : capacity (1 / 2) planeUnitSegment ≠ 0 ∧
    capacity (1 / 2) (planeLineProj (π / 2) '' planeUnitSegment) = 0 := by
  refine ⟨capacity_planeUnitSegment_ne_zero_iff (s := 1 / 2) |>.2 (by norm_num), ?_⟩
  rw [image_planeLineProj_planeUnitSegment, Real.cos_pi_div_two, uIcc_self]
  exact capacity_eq_zero_of_countable (by norm_num) (countable_singleton 0)

/-- Kaufman's theorem for capacities: almost every projection of the unit segment has positive
`1/2`-capacity. -/
example : ∀ᵐ θ, capacity (1 / 2) (planeLineProj θ '' planeUnitSegment) ≠ 0 :=
  ae_capacity_image_planeLineProj_ne_zero (by norm_num)
    (capacity_planeUnitSegment_ne_zero_iff (s := 1 / 2) |>.2 (by norm_num))

/-- Marstrand's projection theorem: almost every projection of the unit segment has dimension
`1`. -/
example : ∀ᵐ θ, dimH (planeLineProj θ '' planeUnitSegment) = 1 := by
  filter_upwards [ae_dimH_image_planeLineProj_eq isCompact_planeUnitSegment.isSigmaCompact]
    with θ h
  rw [h, dimH_planeUnitSegment, min_self]

/-- The exceptional directions in Marstrand's theorem for the unit segment are those with
`cos θ = 0`, in which the projection is a point. -/
example (θ : ℝ) : dimH (planeLineProj θ '' planeUnitSegment) = 1 ↔ Real.cos θ ≠ 0 := by
  rw [image_planeLineProj_planeUnitSegment]
  refine ⟨fun h h0 => by simp [h0] at h, fun h => ?_⟩
  rw [Real.dimH_of_nonempty_interior (by simpa [uIcc] using h)]
  simp

/-- The converse of Kaufman's theorem for length fails: the unit segment has `1`-capacity `0`, but
its projections in all directions with `cos θ ≠ 0` have positive length. -/
example : capacity 1 planeUnitSegment = 0 ∧
    ∀ θ, Real.cos θ ≠ 0 → 0 < volume (planeLineProj θ '' planeUnitSegment) := by
  refine ⟨not_not.1 fun h => (capacity_planeUnitSegment_ne_zero_iff.1 h).false, fun θ h => ?_⟩
  rw [volume_image_planeLineProj_planeUnitSegment]
  simpa using h

/-- The Favard length of the unit segment is `∫₀^π |cos θ| dθ = 2`. -/
theorem setLIntegral_volume_image_planeLineProj_planeUnitSegment :
    ∫⁻ θ in Ico 0 π, volume (planeLineProj θ '' planeUnitSegment) = 2 := by
  have h := setLIntegral_abs_cos_rpow_eq_ofReal_Gamma (α := -1) (by norm_num)
  rw [show (1 : ℝ) - -1 / 2 = 3 / 2 by norm_num, Real.Gamma_three_halves,
    show (1 - -1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one] at h
  simp_rw [volume_image_planeLineProj_planeUnitSegment]
  simp only [neg_neg, ENNReal.rpow_one] at h
  rw [h, ← ENNReal.ofReal_ofNat 2]
  congr 1
  field_simp

/-- No multiple of the `1`-capacity bounds the Favard length: the unit segment has Favard length `2`
and `1`-capacity `0`. -/
example (c : ℝ≥0∞) : ¬∫⁻ θ in Ico 0 π, volume (planeLineProj θ '' planeUnitSegment) ≤
    c * capacity 1 planeUnitSegment := by
  have h : capacity 1 planeUnitSegment = 0 :=
    not_not.1 fun h => (capacity_planeUnitSegment_ne_zero_iff.1 h).false
  rw [setLIntegral_volume_image_planeLineProj_planeUnitSegment, h, mul_zero]
  simp

end TauCeti
