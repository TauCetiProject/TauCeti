/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.MeasureTheory.BesicovitchSet
import TauCeti.Geometry.MeasureTheory.KakeyaDimension
import TauCeti.MeasureTheory.Measure.Hausdorff.Prod
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CantorSet

/-!
# Plane sets with segments in many directions

* There is a compact set in the plane that has zero area, contains a unit segment in every
  direction, and has Hausdorff dimension `2`.
* The bound `1 + dimH E ≤ dimH K` is sharp for a set `E` of directions of fractional dimension:
  there are a set `E` of unit vectors of dimension `log 2 / log 3` and a compact set `K` containing
  the segment from `e` to `2 e` for every `e ∈ E`, with `dimH K = 1 + dimH E`. The example used in
  the proof takes for `E` the unit vectors whose angles lie in the middle-thirds Cantor set, and
  for `K` the union of these segments.
* The bound fails for `E = ∅` and `K = ∅`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

/-- There is a compact set in the plane that has zero area and contains a unit segment in every
direction; its Hausdorff dimension is `2`. -/
theorem exists_isCompact_volume_eq_zero_segment_dimH_eq_two :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ volume K = 0 ∧
      (∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∃ p, segment ℝ p (p + e) ⊆ K) ∧ dimH K = 2 := by
  obtain ⟨K, hK, hK0, hseg⟩ := exists_isCompact_volume_eq_zero_segment
  refine ⟨K, hK, hK0, fun e he => hseg e he.le,
    dimH_eq_two_of_segment_subset hK.isClosed fun e he => ?_⟩
  obtain ⟨p, hp⟩ := hseg e he.le
  exact ⟨p, 1, one_pos, by rwa [one_smul]⟩

/-- The unit vector of angle `φ`. -/
private noncomputable def unitVec (φ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos φ, Real.sin φ]

private theorem differentiable_unitVec : Differentiable ℝ unitVec :=
  differentiable_euclidean.2 fun i => by
    fin_cases i <;> simp [unitVec]

private theorem norm_unitVec (φ : ℝ) : ‖unitVec φ‖ = 1 := by
  simp [unitVec, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The unit vectors with angle in the Cantor set form a set of dimension `log 2 / log 3`. -/
private theorem dimH_image_unitVec_cantorSet :
    dimH (unitVec '' cantorSet) = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  rw [← dimH_cantorSet]
  refine le_antisymm differentiable_unitVec.differentiableOn.dimH_image_le ?_
  -- the angle is recovered from the second coordinate by `arcsin`
  have hφ {φ : ℝ} (h : φ ∈ cantorSet) : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have := cantorSet_subset_unitInterval h
    constructor <;> linarith [this.1, this.2, Real.pi_gt_three]
  have hd : DifferentiableOn ℝ (fun e : EuclideanSpace ℝ (Fin 2) => Real.arcsin (e 1))
      (unitVec '' cantorSet) := by
    rintro _ ⟨φ, h, rfl⟩
    have hsin : Real.sin φ ∈ Ioo (-1 : ℝ) 1 := by
      have hc := Real.cos_pos_of_mem_Ioo (hφ h)
      constructor <;> nlinarith [Real.sin_sq_add_cos_sq φ]
    have harc : DifferentiableAt ℝ Real.arcsin (unitVec φ 1) :=
      Real.differentiableAt_arcsin.2 ⟨by simpa [unitVec] using hsin.1.ne',
        by simpa [unitVec] using hsin.2.ne⟩
    exact (harc.comp (unitVec φ)
      (differentiable_euclidean.1 differentiable_id 1 _)).differentiableWithinAt
  refine (dimH_mono fun φ h => ?_).trans hd.dimH_image_le
  exact ⟨_, mem_image_of_mem _ h, by
    simpa [unitVec] using Real.arcsin_sin (hφ h).1.le (hφ h).2.le⟩

/-- There are a set `E` of unit vectors of dimension `log 2 / log 3` and a compact set `K` in the
plane containing the segment from `e` to `2 e` for every `e ∈ E`, with `dimH K = 1 + dimH E`. So the
bound `1 + dimH E ≤ dimH K` is sharp. The example used in the proof consists of the unit vectors
whose angles lie in the middle-thirds Cantor set and the union of these segments. -/
theorem exists_segment_subset_dimH_eq_one_add :
    ∃ (E K : Set (EuclideanSpace ℝ (Fin 2))), IsCompact K ∧ E ⊆ sphere 0 1 ∧
      (∀ e ∈ E, segment ℝ e (e + (1 : ℝ) • e) ⊆ K) ∧
      dimH E = ENNReal.ofReal (Real.log 2 / Real.log 3) ∧ dimH K = 1 + dimH E := by
  let polar : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => q.1 • unitVec q.2
  have hpolar : Differentiable ℝ polar := by
    have h : Differentiable ℝ fun q : ℝ × ℝ => unitVec q.2 :=
      differentiable_unitVec.comp differentiable_snd
    exact differentiable_fst.smul h
  have hE : unitVec '' cantorSet ⊆ sphere 0 1 := by
    rintro _ ⟨φ, -, rfl⟩
    simp [norm_unitVec]
  have hK : IsCompact (polar '' (Icc 1 2 ×ˢ cantorSet)) :=
    (isCompact_Icc.prod isCompact_cantorSet).image hpolar.continuous
  have hseg : ∀ e ∈ unitVec '' cantorSet,
      segment ℝ e (e + (1 : ℝ) • e) ⊆ polar '' (Icc 1 2 ×ˢ cantorSet) := by
    rintro _ ⟨φ, hφ, rfl⟩ _ hx
    rw [segment_eq_image'] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨(1 + s, φ), ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hφ⟩, by simp [polar, add_smul]⟩
  refine ⟨_, _, hK, hE, hseg, dimH_image_unitVec_cantorSet, le_antisymm ?_ ?_⟩
  · have hIcc : dimH (Icc (1 : ℝ) 2) = 1 := by
      simpa using Real.dimH_of_nonempty_interior (s := Icc (1 : ℝ) 2) (by simp)
    calc dimH (polar '' (Icc 1 2 ×ˢ cantorSet)) ≤ dimH (Icc (1 : ℝ) 2 ×ˢ cantorSet) :=
          hpolar.differentiableOn.dimH_image_le
      _ ≤ dimH (Icc (1 : ℝ) 2) + upperBoxDim cantorSet := dimH_prod_le _ _
      _ = 1 + dimH (unitVec '' cantorSet) := by
          rw [hIcc, upperBoxDim_cantorSet, dimH_image_unitVec_cantorSet]
  · exact one_add_dimH_le_dimH_of_segment_subset hK.isClosed hE
      (image_nonempty.2 ⟨0, zero_mem_cantorSet⟩) fun e he => ⟨e, 1, one_pos, hseg e he⟩

/-- The set of directions has to be nonempty. -/
example : ¬1 + dimH (∅ : Set (EuclideanSpace ℝ (Fin 2))) ≤
    dimH (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
  simp

end TauCeti
