/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.Algebra.Order.Field

/-!
# Lower outer Minkowski content

The lower outer Minkowski content of a set `s` in an extended pseudometric space is the rate at
which a measure charges the shells around `s`,

`μ⁺(s) = liminf_{r → 0⁺} μ(s_r \ s) / r`,

where `s_r = Metric.thickening r s` is the open `r`-neighborhood of `s`. For a finite measure and a
measurable set the numerator is `μ(s_r) - μ(s)`. It is the boundary measure that enters
isoperimetric inequalities for measures with no regularity assumption, such as the definition of
the Cheeger constant.

Lower bounds on outer shell mass obtained using closed neighborhoods also apply to open
neighborhoods. This allows comparison with enlargement estimates stated for open sets,
without any null-boundary hypothesis on the distance levels.

## Main definitions

* `TauCeti.MeasureTheory.lowerOuterMinkowskiContent μ s`: the lower outer Minkowski content of `s`.

## Main results

* `MeasureTheory.NullMeasurableSet.lowerOuterMinkowskiContent_eq_liminf_sub`: for a null-measurable
  set of finite measure, `μ⁺(s) = liminf_{r → 0⁺} (μ(s_r) - μ(s)) / r`.
* `TauCeti.MeasureTheory.lowerOuterMinkowskiContent_eq_liminf_cthickening`: closed neighborhoods
  give the same content as open ones.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

section Defs

variable {X F : Type*} [PseudoEMetricSpace X] [FunLike F (Set X) ℝ≥0∞]

/-- The *lower outer Minkowski content* `μ⁺(s) = liminf_{r → 0⁺} μ(s_r \ s) / r` of a set `s`,
where `s_r` is the open `r`-neighborhood of `s`. -/
noncomputable def lowerOuterMinkowskiContent (μ : F) (s : Set X) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ μ (thickening r s \ s) / ENNReal.ofReal r) (𝓝[>] 0)

/-- The defining formula of the lower outer Minkowski content. -/
theorem lowerOuterMinkowskiContent_def (μ : F) (s : Set X) :
    lowerOuterMinkowskiContent μ s =
      liminf (fun r : ℝ ↦ μ (thickening r s \ s) / ENNReal.ofReal r) (𝓝[>] 0) :=
  (rfl)

/-- The empty set has lower outer Minkowski content `0`. -/
@[simp]
theorem lowerOuterMinkowskiContent_empty [OuterMeasureClass F X] (μ : F) :
    lowerOuterMinkowskiContent μ (∅ : Set X) = 0 := by
  simp [lowerOuterMinkowskiContent_def]

/-- The whole space has lower outer Minkowski content `0`. -/
@[simp]
theorem lowerOuterMinkowskiContent_univ [OuterMeasureClass F X] (μ : F) :
    lowerOuterMinkowskiContent μ (univ : Set X) = 0 := by
  simp [lowerOuterMinkowskiContent_def]

/-- The zero measure gives every set lower outer Minkowski content `0`. -/
@[simp]
theorem lowerOuterMinkowskiContent_zero [MeasurableSpace X] (s : Set X) :
    lowerOuterMinkowskiContent (0 : Measure X) s = 0 := by
  simp [lowerOuterMinkowskiContent_def]

/-- For a null-measurable set `s` of finite measure, the lower outer Minkowski content is
`liminf_{r → 0⁺} (μ(s_r) - μ(s)) / r`. -/
theorem _root_.MeasureTheory.NullMeasurableSet.lowerOuterMinkowskiContent_eq_liminf_sub
    [MeasurableSpace X] {μ : Measure X} {s : Set X} (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) :
    lowerOuterMinkowskiContent μ s =
      liminf (fun r : ℝ ↦ (μ (thickening r s) - μ s) / ENNReal.ofReal r) (𝓝[>] 0) := by
  rw [lowerOuterMinkowskiContent_def]
  refine liminf_congr ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [measure_sdiff (self_subset_thickening hr s) hs hμs]

end Defs

/-- The lower outer Minkowski content of any set can be computed with closed neighborhoods in place
of open ones. This holds for any outer measure, without a measurable space on the ambient type. -/
theorem lowerOuterMinkowskiContent_eq_liminf_cthickening
    {X F : Type*} [PseudoEMetricSpace X] [FunLike F (Set X) ℝ≥0∞] [OuterMeasureClass F X]
    (μ : F) (s : Set X) :
    lowerOuterMinkowskiContent μ s =
      liminf (fun r : ℝ ↦ μ (cthickening r s \ s) / ENNReal.ofReal r) (𝓝[>] 0) := by
  rw [lowerOuterMinkowskiContent_def]
  refine le_antisymm (liminf_le_liminf (.of_forall fun r ↦
    ENNReal.div_le_div_right (measure_mono
      (sdiff_subset_sdiff_left (thickening_subset_cthickening r s))) _)) ?_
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
