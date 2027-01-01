/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.Algebra.Order.Field

/-!
# Open and closed neighborhoods in lower Minkowski content

Lower bounds on outer shell mass obtained using closed neighborhoods also apply to open
neighborhoods. This allows comparison with enlargement estimates stated for open sets,
without any null-boundary hypothesis on the distance levels.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

/-- The lower outer Minkowski content of any set is the same for open and closed
neighborhoods. This holds for any outer measure, without a measurable space on the ambient type. -/
theorem liminf_cthickening_sdiff_div_eq_liminf_thickening_sdiff_div
    {X F : Type*} [PseudoEMetricSpace X] [FunLike F (Set X) ℝ≥0∞] [OuterMeasureClass F X]
    (μ : F) (s : Set X) :
    liminf (fun r : ℝ ↦ μ (cthickening r s \ s) / ENNReal.ofReal r) (𝓝[>] 0) =
      liminf (fun r : ℝ ↦ μ (thickening r s \ s) / ENNReal.ofReal r) (𝓝[>] 0) := by
  refine le_antisymm ?_ (liminf_le_liminf (.of_forall fun r ↦
    ENNReal.div_le_div_right (measure_mono
      (sdiff_subset_sdiff_left (thickening_subset_cthickening r s))) _))
  -- Compare the closed shell at scale a r with the open shell at r, then let a ↑ 1.
  let L := liminf (fun r : ℝ ↦ μ (cthickening r s \ s) / ENNReal.ofReal r) (𝓝[>] 0)
  have ht : Tendsto (fun a : ℝ ↦ ENNReal.ofReal a * L) (𝓝[<] 1) (𝓝 L) := by
    simpa using ENNReal.Tendsto.mul_const (b := L)
      (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id (x := 𝓝 (1 : ℝ))))) (.inl (by simp))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha
  refine (mul_le_mul_right ((TauCeti.tendsto_const_mul_nhdsGT_zero ha.1).liminf_le_liminf_comp
    (u := fun r ↦ μ (cthickening r s \ s) / ENNReal.ofReal r)) _).trans ?_
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Function.comp_apply, ENNReal.ofReal_mul ha.1.le, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 ha.1).ne'
      ENNReal.ofReal_ne_top]
  exact ENNReal.div_le_div_right (measure_mono (sdiff_subset_sdiff_left
    (cthickening_subset_thickening' hr (mul_lt_of_lt_one_left hr ha.2) s))) _

end TauCeti.MeasureTheory
