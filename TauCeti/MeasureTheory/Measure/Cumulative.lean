/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Interval

/-!
# The cumulative function of a probability measure as a map to the unit interval

The cumulative function of a probability measure `μ` on an ordered space `α` sends `x` to the mass
`μ (Iic x)`. It is a monotone map from `α` to the unit interval, which identifies two points
`x ≤ y` exactly when the interval `Ioc x y` is null. If `μ` has no atoms, it is continuous, and on
a compact connected ordered space it is then a quotient map onto the unit interval. This is how
monotone quotient maps with prescribed fibres are obtained from measures with prescribed null
intervals.

On the real line, the values of `MeasureTheory.Measure.cumulative` are those of Mathlib's
`ProbabilityTheory.cdf`, which is a real-valued Stieltjes function.

## Main declarations

* `MeasureTheory.Measure.cumulative`: the cumulative function, with values in the unit interval.
* `MeasureTheory.Measure.cumulative_eq_cumulative_iff`: its fibres.
* `MeasureTheory.Measure.continuous_cumulative`, `MeasureTheory.Measure.isQuotientMap_cumulative`:
  its continuity, and the quotient map onto the unit interval, for a measure without atoms.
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

/-- The cumulative function of a probability measure identifies two points exactly when the
interval between them is null. -/
theorem cumulative_eq_cumulative_iff [ClosedIicTopology α] [OpensMeasurableSpace α] {x y : α}
    (hxy : x ≤ y) : μ.cumulative x = μ.cumulative y ↔ μ (Ioc x y) = 0 := by
  rw [← Iic_sdiff_Iic, ← measureReal_eq_zero_iff,
    measureReal_sdiff (Iic_subset_Iic.2 hxy) measurableSet_Iic, sub_eq_zero, Subtype.ext_iff,
    coe_cumulative, coe_cumulative, eq_comm]

variable [OrderTopology α] [FirstCountableTopology α] [OpensMeasurableSpace α]
  [NullSingletonClass μ]

/-- The cumulative function of a probability measure without atoms is continuous. -/
theorem continuous_cumulative : Continuous μ.cumulative := by
  have h := μ.continuous_cumulative_restrict_lt_top
  simp only [measure_lt_top, ofPred_true, restrict_univ] at h
  exact ((ENNReal.continuousOn_toReal.comp_continuous h fun _ ↦ measure_ne_top _ _)).subtype_mk _

/-- The cumulative function of a probability measure without atoms on a compact connected ordered
space is a quotient map onto the unit interval. -/
theorem isQuotientMap_cumulative [BoundedOrder α] [CompactSpace α] [PreconnectedSpace α] :
    IsQuotientMap μ.cumulative :=
  .of_surjective_continuous
    (fun z ↦ mem_range_of_exists_le_of_exists_ge μ.continuous_cumulative
      ⟨⊥, by simp⟩ ⟨⊤, by simpa using unitInterval.le_one'⟩)
    μ.continuous_cumulative

end LinearOrder

end MeasureTheory.Measure
