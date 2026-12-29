/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Euclidean.PlaneProjection.Length
import TauCeti.MeasureTheory.Measure.Hausdorff.Capacity
import TauCeti.MeasureTheory.Measure.Hausdorff.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CantorSet

/-!
# The projections of the Cantor dust

The Cantor dust, the product of two copies of the middle-thirds Cantor set, is a compact null set of
the plane of dimension `2 log 2 / log 3 > 1`. So almost every projection of it has positive length,
and its Favard length is positive. The projection onto the first axis is the Cantor set, which has
length zero: the exceptional null set of directions in Marstrand's theorem can be nonempty.
-/

public section

open MeasureTheory Set
open scoped Real

namespace TauCeti

/-- The Cantor dust in the Euclidean plane. -/
noncomputable def cantorDust : Set (EuclideanSpace ℝ (Fin 2)) :=
  euclideanPlaneEquivProdL.symm '' (cantorSet ×ˢ cantorSet)

theorem isCompact_cantorDust : IsCompact cantorDust :=
  (isCompact_cantorSet.prod isCompact_cantorSet).image (ContinuousLinearEquiv.continuous _)

/-- The Cantor dust has Hausdorff dimension `2 log 2 / log 3`. -/
theorem dimH_cantorDust : dimH cantorDust = ENNReal.ofReal (2 * (Real.log 2 / Real.log 3)) := by
  have hdim : dimH (cantorSet ×ˢ cantorSet) = dimH cantorSet + dimH cantorSet :=
    isCompact_cantorSet.isSigmaCompact.dimH_prod_eq_add isCompact_cantorSet.isSigmaCompact
      ⟨0, zero_mem_cantorSet⟩ ⟨0, zero_mem_cantorSet⟩
      (upperBoxDim_cantorSet.trans dimH_cantorSet.symm)
  have h : 0 ≤ Real.log 2 / Real.log 3 := by positivity
  rw [cantorDust, ContinuousLinearEquiv.dimH_image, hdim, dimH_cantorSet,
    ← ENNReal.ofReal_add h h, two_mul]

theorem one_lt_dimH_cantorDust : 1 < dimH cantorDust := by
  have hlog : Real.log 3 < 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [dimH_cantorDust, ENNReal.one_lt_ofReal, ← mul_div_assoc]
  exact (one_lt_div (Real.log_pos (by norm_num))).2 hlog

/-- Almost every projection of the Cantor dust has positive length. -/
example : ∀ᵐ θ, 0 < volume (planeLineProj θ '' cantorDust) :=
  isCompact_cantorDust.isSigmaCompact.ae_volume_image_planeLineProj_pos one_lt_dimH_cantorDust

/-- The projection of the Cantor dust onto the first axis has length zero. -/
example : volume (planeLineProj 0 '' cantorDust) = 0 := by
  refine measure_mono_null ?_ volume_cantorSet
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  simpa [planeLineProj_zero_apply] using hp.1

/-- The Favard length of the Cantor dust is positive. -/
example : 0 < ∫⁻ θ in Ico 0 π, volume (planeLineProj θ '' cantorDust) := by
  refine lt_of_lt_of_le ?_
    (pi_sq_mul_capacity_le_setLIntegral_volume_image_planeLineProj cantorDust)
  have hcap : capacity 1 cantorDust ≠ 0 :=
    capacity_ne_zero_of_lt_dimH isCompact_cantorDust (by simpa using one_lt_dimH_cantorDust)
  exact ENNReal.mul_pos (by simp) hcap

end TauCeti
