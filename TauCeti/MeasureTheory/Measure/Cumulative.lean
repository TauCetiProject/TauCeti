/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.Topology.Instances.ENNReal

/-!
# The cumulative function of a probability measure as a map to the unit interval

The cumulative function of a probability measure `μ` on a preordered measurable space `α` sends `x`
to the mass `μ (Iic x)`. It is a monotone map from `α` to the unit interval.

If `α` is a linear order with a topology whose open sets are measurable and whose intervals `Iic x`
are closed, this map identifies two points `x ≤ y` exactly when the interval `Ioc x y` is null. If
moreover the topology is order-closed and first countable, as the order topology of the real line
and of the unit interval are, and if points are null for `μ`, then the map is continuous, and for
compact `α` it is a quotient map onto the unit interval. This is how monotone quotient maps with
prescribed fibres are obtained from measures with prescribed null intervals.

On the real line, the values of `MeasureTheory.Measure.cumulative` are those of Mathlib's
`ProbabilityTheory.cdf`, which is a real-valued Stieltjes function.

## Main declarations

* `MeasureTheory.Measure.cumulative`: the cumulative function, with values in the unit interval.
* `MeasureTheory.Measure.cumulative_eq_cumulative_iff`: its fibres.
* `MeasureTheory.Measure.continuous_cumulative`, `MeasureTheory.Measure.isQuotientMap_cumulative`:
  its continuity, and the quotient map onto the unit interval, for a measure for which points are
  null, on a linear order with a first countable order-closed topology.
-/

public section

open Set Topology ProbabilityTheory

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

section Preorder

variable [Preorder α]

/-- The cumulative function `x ↦ μ (Iic x)` of a probability measure, as a map to the unit
interval. -/
noncomputable def cumulative (μ : Measure α) [IsProbabilityMeasure μ] (x : α) : unitInterval :=
  ⟨μ.real (Iic x), measureReal_nonneg, measureReal_le_one⟩

variable (μ : Measure α) [IsProbabilityMeasure μ]

@[simp]
theorem coe_cumulative (x : α) : (μ.cumulative x : ℝ) = μ.real (Iic x) :=
  (rfl)

/-- On the real line, the cumulative function is Mathlib's cumulative distribution function. -/
theorem coe_cumulative_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    (μ.cumulative x : ℝ) = cdf μ x := by
  rw [coe_cumulative, cdf_eq_real]

/-- The cumulative function of a probability measure is monotone. -/
theorem monotone_cumulative : Monotone μ.cumulative := fun _ _ h ↦
  Subtype.coe_le_coe.1 <| by simpa using measureReal_mono (Iic_subset_Iic.2 h)

@[simp]
theorem cumulative_top [OrderTop α] : μ.cumulative ⊤ = 1 :=
  Subtype.ext <| by simp

end Preorder

@[simp]
theorem cumulative_bot [PartialOrder α] [OrderBot α] (μ : Measure α) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : μ.cumulative ⊥ = 0 :=
  Subtype.ext <| by simp [measureReal_def]

section LinearOrder

variable [LinearOrder α] [TopologicalSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

/-- On a linear order with closed intervals `Iic x` and measurable open sets, the cumulative
function of a probability measure identifies two points `x ≤ y` exactly when the interval `Ioc x y`
is null. -/
theorem cumulative_eq_cumulative_iff [ClosedIicTopology α] [OpensMeasurableSpace α] {x y : α}
    (hxy : x ≤ y) : μ.cumulative x = μ.cumulative y ↔ μ (Ioc x y) = 0 := by
  rw [← Iic_sdiff_Iic, ← measureReal_eq_zero_iff,
    measureReal_sdiff (Iic_subset_Iic.2 hxy) measurableSet_Iic, sub_eq_zero, Subtype.ext_iff,
    coe_cumulative, coe_cumulative, eq_comm]

variable [OrderClosedTopology α] [FirstCountableTopology α] [OpensMeasurableSpace α]
  [NullSingletonClass μ]

/-- On a linear order with a first countable order-closed topology and measurable open sets, the
cumulative function of a probability measure for which points are null is continuous. -/
theorem continuous_cumulative : Continuous μ.cumulative := by
  have hμ : Continuous fun x ↦ μ (Iic x) := continuous_iff_continuousAt.2 fun x ↦ by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 x) measurableSet_Iic
      (fun _ ↦ measurableSet_Iic) ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) x)] with z hz
    obtain h | h := lt_or_gt_of_ne hz
    · filter_upwards [eventually_gt_nhds h] with y hy using iff_of_true hy.le h.le
    · filter_upwards [eventually_lt_nhds h] with y hy using iff_of_false hy.not_ge h.not_ge
  exact (hμ.ennreal_toReal fun _ ↦ measure_ne_top _ _).subtype_mk _

/-- On a linear order with a compact, first countable, order-closed topology and measurable open
sets, the cumulative function of a probability measure for which points are null is a quotient map
onto the unit interval. The space need not be connected: the cumulative function does not jump
across a gap of the order. -/
theorem isQuotientMap_cumulative [CompactSpace α] : IsQuotientMap μ.cumulative := by
  have hc := μ.continuous_cumulative
  refine .of_surjective_continuous (fun z ↦ ?_) hc
  have : Nonempty α := μ.nonempty_of_neZero
  obtain ⟨m, -, hm⟩ := (isCompact_univ (X := α)).exists_isLeast univ_nonempty
  obtain ⟨M, -, hM⟩ := (isCompact_univ (X := α)).exists_isGreatest univ_nonempty
  have hm0 : μ.cumulative m = 0 := Subtype.ext <| by
    simp [IsMin.Iic_eq fun x _ ↦ hm (mem_univ x), measureReal_def]
  have hM1 : μ.cumulative M = 1 := Subtype.ext <| by
    simp [IsTop.Iic_eq fun x ↦ hM (mem_univ x)]
  -- Nothing lies between the last point `x` of value at most `z` and the first point `y` of value
  -- at least `z`, so if `x < y` then `Ioc x y = {y}` is null and the two values agree.
  obtain ⟨x, hxz, hx⟩ := (isClosed_Iic.preimage hc).isCompact.exists_isGreatest
    (⟨m, hm0.trans_le unitInterval.nonneg'⟩ : (μ.cumulative ⁻¹' Iic z).Nonempty)
  obtain ⟨y, hzy, hy⟩ := (isClosed_Ici.preimage hc).isCompact.exists_isLeast
    (⟨M, unitInterval.le_one'.trans_eq hM1.symm⟩ : (μ.cumulative ⁻¹' Ici z).Nonempty)
  refine ⟨x, le_antisymm hxz ?_⟩
  obtain hyx | hxy := le_or_gt y x
  · exact hzy.trans (μ.monotone_cumulative hyx)
  have hcov : x ⋖ y := ⟨hxy, fun w hxw hwy ↦
    (le_total (μ.cumulative w) z).elim (fun h ↦ (hx h).not_gt hxw) fun h ↦ (hy h).not_gt hwy⟩
  have h : μ.cumulative x = μ.cumulative y := (μ.cumulative_eq_cumulative_iff hxy.le).2 <| by
    rw [hcov.Ioc_eq, measure_singleton]
  rw [h]
  exact hzy

end LinearOrder

end MeasureTheory.Measure
