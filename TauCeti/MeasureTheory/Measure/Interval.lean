/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Topology.Instances.ENNReal

/-!
# Measures of intervals

Mathlib's `MeasureTheory.tendsto_measure_Ioc_atBot` lets the left endpoint of `(x, a]` go to
`-∞`. This file adds the analogous limits for `(x, a)` and `[x, a]`, and the right-continuity of
`x ↦ μ (-∞, x]` and `x ↦ μ (-∞, x)` at `a` from the right, where both tend to `μ (-∞, a]`.
Reflection exchanges the two open tails, and a negation-invariant measure gives `(-∞, x]` and
`(-x, ∞)` the same mass when `{-x}` is null.

On `ℝ`, a uniform bound `C` on the mass of the unit windows `[a, a + 1]` bounds the mass of
longer windows linearly in their length, and so makes the measure locally finite.

## Main results

* `MeasureTheory.ae_restrict_Ioc_mem_Ioo`: for a measure with null singletons, almost every point
  of `(a, b]` lies in `(a, b)`.
* `MeasureTheory.tendsto_measure_Ioo_atBot`, `MeasureTheory.tendsto_measure_Icc_atBot`:
  `μ (x, a) → μ (-∞, a)` and `μ [x, a] → μ (-∞, a]` as `x → -∞`.
* `MeasureTheory.measureReal_Ioc_eq_sub`: the real mass of `(a, b]` is the increment of
  `x ↦ μ.real (-∞, x]` from `a` to `b`, provided `μ (-∞, b]` is finite.
* `MeasureTheory.tendsto_measure_Iio_nhdsGT`, `MeasureTheory.tendsto_measure_Iic_nhdsGT`:
  `μ (-∞, x) → μ (-∞, a]` and `μ (-∞, x] → μ (-∞, a]` as `x → a⁺`, provided some `μ (-∞, r)`,
  respectively `μ (-∞, r]`, with `r > a` is finite;
  `MeasureTheory.tendsto_measureReal_Iio_nhdsGT` is the real-valued form of the first for a finite
  measure, and `MeasureTheory.tendsto_measureReal_Ioi_nhdsLT` is its order dual;
  `MeasureTheory.tendsto_measureReal_Iic_nhdsGT` is the real-valued form of the second.
* `MeasureTheory.tendsto_measure_Ioc_nhdsLT`: `μ (x, a] → μ {a}` as `x → a⁻`, provided some
  `μ (r, a]` with `r < a` is finite.
* `MeasureTheory.Measure.continuousWithinAt_Iio_measure_Iic`: the cumulative function of an
  atomless measure is left-continuous, without a finiteness assumption.
* `MeasureTheory.Measure.continuous_cumulative_restrict_lt_top`: restricting an atomless
  measure to points with finite original cumulative mass makes its extended-valued cumulative
  function continuous, even in the presence of immediate right-hand explosion.
* `MeasureTheory.Measure.continuous_measure_Iic`: the cumulative function of a finite atomless
  measure is continuous.
* `MeasureTheory.continuousOn_measure_Ico`: if `μ [a, b)` is finite and no point of `[a, b)` has
  positive mass, then `t ↦ μ [a, t)` is continuous on `[a, b]`.
* `IsCompact.exists_mem_measureReal_Iio_inter_eq`: for an atomless measure, the real mass of a
  nonempty compact set before one of its points takes all values from `0` to that of the set.
* `MeasureTheory.Measure.tendsto_measureReal_Icc_neg_mul_atTop`: the real mass of symmetric
  intervals with endpoints `±δx` tends to the total mass of a finite real measure when `δ > 0`.
* `MeasureTheory.tendsto_measureReal_Ioi_atBot`: the real mass of the ray `(x, ∞)` tends to
  the total mass of a finite measure as `x → -∞`.
* `MeasureTheory.Measure.tendsto_measureReal_Iic_atTop`: the real mass of the ray `(-∞, x]` of a
  finite measure tends to the total mass as `x → ∞`.
* `MeasureTheory.Measure.tendsto_measureReal_Ioi_atTop`,
  `MeasureTheory.Measure.tendsto_rpow_mul_measureReal_Ioi_of_nonpos`: the real mass
  `μ.real (Ioi x)` of the open right tail of a measure tends to `0` (infinite right tails have
  real mass `0` by convention), also after weighting by `x ^ α` for `α ≤ 0`.
* `MeasureTheory.Measure.map_neg_real_Ioi`: the right tail of a reflected measure is its left tail.
* `MeasureTheory.Measure.measure_Iic_neg_eq_measure_Ici`, `measure_Iio_neg_eq_measure_Ioi`,
  `measureReal_Iio_neg_eq_measureReal_Ioi`, `measure_Iic_eq_measure_Ioi_neg`,
  `measureReal_Iic_eq_measureReal_Ioi_neg`: a negation-invariant measure on an ordered additive
  group assigns equal measure to opposite half-lines (and to `Iic x` and `Ioi (-x)` when
  `μ {-x} = 0`). On a linearly ordered group, `{y | x ≤ |y|}` has twice the measure of `Ici x` for
  `0 < x` (`measure_setOf_le_abs`). For a negation-invariant probability measure on a linearly
  ordered additive group, `Ici 0` and `Iic 0` have measure at least `2⁻¹`, `Ioi 0` and `Iio 0` have
  measure at most `2⁻¹`, and all four have measure `2⁻¹` when `μ {0} = 0`
  (`inv_two_le_measure_Ici_zero`, `inv_two_le_measure_Iic_zero`, `measure_Ioi_zero_le_inv_two`,
  `measure_Iio_zero_le_inv_two`, `measure_Ioi_zero_eq_inv_two`, `measure_Iio_zero_eq_inv_two`,
  `measure_Ici_zero_eq_inv_two`, `measure_Iic_zero_eq_inv_two`).
* `MeasureTheory.Measure.measure_Icc_add_natCast_le`,
  `MeasureTheory.Measure.isLocallyFiniteMeasure_of_measure_Icc_add_one_le`: a measure on `ℝ`
  whose unit windows `[a, a + 1]` have mass at most `C` gives `[a, a + n]` mass at most
  `(n + 1) * C`, and is locally finite.
* `MeasureTheory.ae_le_of_measure_Iio_eq_zero`: a measure without mass on `(-∞, a)` is carried
  by `[a, ∞)`.
* `MeasureTheory.Measure.measureReal_inter_Iio_add_one`,
  `MeasureTheory.Measure.measureReal_Iio_add_one`: for a finite measure on `ℕ`, moving the cut from
  `k` to `k + 1` adds the mass at `k`.
* `MeasureTheory.Measure.measure_Ici_eq_singleton_add_Ioi`,
  `MeasureTheory.Measure.measureReal_Ici_eq_singleton_add_Ioi`: on a partial order with measurable
  singletons, the mass of `[a, ∞)` is the mass of `{a}` plus the mass of `(a, ∞)`.
* `MeasureTheory.Measure.exists_isProbabilityMeasure_forall_subset_Ioi`: on a linear order
  without a greatest element in which `atTop` is countably generated (that is, with a countable
  cofinal subset), if the rays `(-∞, x]` are closed and open sets are measurable (so that these rays
  are measurable), a measure that is finite on some `(b, ∞)` agrees on some `(x₁, ∞)` with a
  probability measure without mass on a given `(-∞, a]`, so there every tail behaviour at `∞` of
  such a measure is that of a probability law.
-/

public section

open Set Filter
open scoped Topology ENNReal NNReal

namespace MeasureTheory

namespace Measure

section NegInvariant

variable {α : Type*} [AddCommGroup α] [MeasurableSpace α] [MeasurableNeg α]

section
variable [PartialOrder α] [IsOrderedAddMonoid α] (μ : Measure α) [μ.IsNegInvariant]

/-- A negation-invariant measure on an ordered additive group gives `Iic (-x)` and `Ici x` the
same measure. -/
theorem measure_Iic_neg_eq_measure_Ici (x : α) : μ (Iic (-x)) = μ (Ici x) := by
  simpa only [Set.neg_Ici] using measure_neg μ (Ici x)

/-- A negation-invariant measure on an ordered additive group gives `Iio (-x)` and `Ioi x` the
same measure. -/
theorem measure_Iio_neg_eq_measure_Ioi (x : α) : μ (Iio (-x)) = μ (Ioi x) := by
  simpa only [Set.neg_Ioi] using measure_neg μ (Ioi x)

/-- A negation-invariant measure on an ordered additive group gives `Iio (-x)` and `Ioi x` the
same mass. -/
theorem measureReal_Iio_neg_eq_measureReal_Ioi (x : α) : μ.real (Iio (-x)) = μ.real (Ioi x) := by
  rw [Measure.real, Measure.real, measure_Iio_neg_eq_measure_Ioi]

/-- A negation-invariant measure on an ordered additive group gives the same measure to `Iic x` as
to `Ioi (-x)`, provided the point `-x` is null. -/
theorem measure_Iic_eq_measure_Ioi_neg {x : α} (hnull : μ {-x} = 0) : μ (Iic x) = μ (Ioi (-x)) := by
  rw [← neg_neg x, μ.measure_Iic_neg_eq_measure_Ici (-x), neg_neg,
    ← measure_congr (Ioi_ae_eq_Ici' hnull)]

/-- A negation-invariant measure on an ordered additive group gives the same mass to `Iic x` as to
`Ioi (-x)`, provided the point `-x` is null. -/
theorem measureReal_Iic_eq_measureReal_Ioi_neg {x : α} (hnull : μ {-x} = 0) :
    μ.real (Iic x) = μ.real (Ioi (-x)) := by
  rw [Measure.real, Measure.real, measure_Iic_eq_measure_Ioi_neg μ hnull]

end

/-- A negation-invariant measure on a linearly ordered additive group gives the set of points of
absolute value at least `x > 0` twice the measure of `Ici x`. -/
theorem measure_setOf_le_abs [LinearOrder α] [IsOrderedAddMonoid α] [TopologicalSpace α]
    [ClosedIciTopology α] [OpensMeasurableSpace α] (μ : Measure α) [μ.IsNegInvariant] {x : α}
    (hx : 0 < x) : μ {y | x ≤ |y|} = 2 * μ (Ici x) := by
  have hunion : {y | x ≤ |y|} = Iic (-x) ∪ Ici x := by
    ext y
    rw [mem_ofPred_eq, le_abs', mem_union, mem_Iic, mem_Ici]
  rw [hunion, measure_union (Iic_disjoint_Ici.2 (neg_lt_self hx).not_ge) measurableSet_Ici,
    measure_Iic_neg_eq_measure_Ici, two_mul]

section
variable [LinearOrder α] [IsOrderedAddMonoid α] (μ : Measure α) [IsProbabilityMeasure μ]
  [μ.IsNegInvariant]

/-- A negation-invariant probability measure on a linearly ordered additive group gives `Ici 0`
measure at least `2⁻¹`. -/
theorem inv_two_le_measure_Ici_zero : (2⁻¹ : ℝ≥0∞) ≤ μ (Ici 0) := by
  have hneg : μ (Iic 0) = μ (Ici 0) := by simpa [neg_zero] using μ.measure_Iic_neg_eq_measure_Ici 0
  have h1 : (1 : ℝ≥0∞) ≤ 2 * μ (Ici 0) := by
    simpa only [Iic_union_Ici, measure_univ, hneg, two_mul] using
      measure_union_le (μ := μ) (Iic 0) (Ici 0)
  simpa [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ← mul_assoc] using
    mul_le_mul_of_nonneg_left h1 (bot_le : (0 : ℝ≥0∞) ≤ 2⁻¹)

/-- A negation-invariant probability measure on a linearly ordered additive group gives `Iic 0`
measure at least `2⁻¹`. -/
theorem inv_two_le_measure_Iic_zero : (2⁻¹ : ℝ≥0∞) ≤ μ (Iic 0) := by
  rw [← neg_zero, μ.measure_Iic_neg_eq_measure_Ici]; exact μ.inv_two_le_measure_Ici_zero

section
variable [TopologicalSpace α] [ClosedIicTopology α] [OpensMeasurableSpace α]

/-- A negation-invariant probability measure on a linearly ordered additive group with measurable
open rays gives `Ioi 0` measure at most `2⁻¹`. -/
theorem measure_Ioi_zero_le_inv_two : μ (Ioi 0) ≤ 2⁻¹ := by
  have hneg : μ (Iio 0) = μ (Ioi 0) := by simpa [neg_zero] using μ.measure_Iio_neg_eq_measure_Ioi 0
  have h2 : 2 * μ (Ioi 0) ≤ 1 := by
    rw [two_mul]; nth_rw 1 [← hneg]
    rw [← measure_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (lt_trans h₁ h₂).false) measurableSet_Ioi]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  simpa [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ← mul_assoc] using
    mul_le_mul_of_nonneg_left h2 (bot_le : (0 : ℝ≥0∞) ≤ 2⁻¹)

/-- A negation-invariant probability measure on a linearly ordered additive group with measurable
open rays gives `Iio 0` measure at most `2⁻¹`. -/
theorem measure_Iio_zero_le_inv_two : μ (Iio 0) ≤ 2⁻¹ := by
  rw [← neg_zero, μ.measure_Iio_neg_eq_measure_Ioi]; exact μ.measure_Ioi_zero_le_inv_two

/-- A negation-invariant probability measure on a linearly ordered additive group with `μ {0} = 0`
gives `Ioi 0` measure `2⁻¹`. -/
theorem measure_Ioi_zero_eq_inv_two (h0 : μ {0} = 0) : μ (Ioi 0) = 2⁻¹ :=
  le_antisymm μ.measure_Ioi_zero_le_inv_two
    (measure_congr (Ioi_ae_eq_Ici' h0) ▸ μ.inv_two_le_measure_Ici_zero)

/-- A negation-invariant probability measure on a linearly ordered additive group with `μ {0} = 0`
gives `Iio 0` measure `2⁻¹`. -/
theorem measure_Iio_zero_eq_inv_two (h0 : μ {0} = 0) : μ (Iio 0) = 2⁻¹ := by
  rw [← neg_zero, μ.measure_Iio_neg_eq_measure_Ioi]; exact μ.measure_Ioi_zero_eq_inv_two h0

/-- A negation-invariant probability measure on a linearly ordered additive group with `μ {0} = 0`
gives `Ici 0` measure `2⁻¹`. -/
theorem measure_Ici_zero_eq_inv_two (h0 : μ {0} = 0) : μ (Ici 0) = 2⁻¹ :=
  (measure_congr (Ioi_ae_eq_Ici' h0)).symm.trans (μ.measure_Ioi_zero_eq_inv_two h0)

/-- A negation-invariant probability measure on a linearly ordered additive group with `μ {0} = 0`
gives `Iic 0` measure `2⁻¹`. -/
theorem measure_Iic_zero_eq_inv_two (h0 : μ {0} = 0) : μ (Iic 0) = 2⁻¹ := by
  rw [← neg_zero, μ.measure_Iic_neg_eq_measure_Ici]; exact μ.measure_Ici_zero_eq_inv_two h0

end
end
end NegInvariant

end Measure

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- A measure that gives no mass to `(-∞, a)` is carried by `[a, ∞)`: almost every point is at
least `a`. -/
theorem ae_le_of_measure_Iio_eq_zero [LinearOrder α] {a : α} (h : μ (Iio a) = 0) :
    ∀ᵐ x ∂μ, a ≤ x :=
  measure_mono_null (fun x (hx : ¬a ≤ x) ↦ (not_le.1 hx : x < a)) h

/-- For a measure with null singletons, almost every point of `(a, b]` lies in `(a, b)`. -/
theorem ae_restrict_Ioc_mem_Ioo [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
    [OpensMeasurableSpace α] [NullSingletonClass μ] (a b : α) :
    ∀ᵐ x ∂μ.restrict (Ioc a b), x ∈ Ioo a b := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

section Preorder

variable [Preorder α] [(atBot : Filter α).IsCountablyGenerated]

/-- The measure of `(x, a)` tends to the measure of `(-∞, a)` as `x → -∞`. -/
theorem tendsto_measure_Ioo_atBot [NoMinOrder α] (μ : Measure α) (a : α) :
    Tendsto (fun x => μ (Ioo x a)) atBot (𝓝 (μ (Iio a))) := by
  rw [← iUnion_Ioo_left]
  exact tendsto_measure_iUnion_atBot (monotone_id.Ioo antitone_const)

/-- The measure of `[x, a]` tends to the measure of `(-∞, a]` as `x → -∞`. -/
theorem tendsto_measure_Icc_atBot (μ : Measure α) (a : α) :
    Tendsto (fun x => μ (Icc x a)) atBot (𝓝 (μ (Iic a))) := by
  rw [← iUnion_Icc_left]
  exact tendsto_measure_iUnion_atBot (monotone_id.Icc antitone_const)

/-- For a finite measure, the real mass of `(x, ∞)` tends to the total real mass as `x → -∞`. -/
theorem tendsto_measureReal_Ioi_atBot [NoMinOrder α] (μ : Measure α) [IsFiniteMeasure μ] :
    Tendsto (fun x => μ.real (Ioi x)) atBot (𝓝 (μ.real univ)) := by
  have h := tendsto_measure_iUnion_atBot (μ := μ) (s := fun x : α ↦ Ioi x)
    fun _ _ ↦ Ioi_subset_Ioi
  rw [iUnion_Ioi] at h
  simp only [measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp h

/-- For a finite measure, the real mass of `(-∞, x]` tends to the total real mass as `x → ∞`. -/
theorem Measure.tendsto_measureReal_Iic_atTop {α : Type*} [Preorder α] [MeasurableSpace α]
    [(atTop : Filter α).IsCountablyGenerated] (μ : Measure α) [IsFiniteMeasure μ] :
    Tendsto (fun x ↦ μ.real (Iic x)) atTop (𝓝 (μ.real univ)) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (tendsto_measure_Iic_atTop μ)

end Preorder

/-- If `μ (-∞, b]` is finite, then the real mass of `(a, b]` is the increment of
`x ↦ μ.real (-∞, x]` from `a` to `b`. -/
theorem measureReal_Ioc_eq_sub [LinearOrder α] [TopologicalSpace α] [ClosedIicTopology α]
    [OpensMeasurableSpace α] {a b : α} (hab : a ≤ b) (hb : μ (Iic b) ≠ ∞ := by finiteness) :
    μ.real (Ioc a b) = μ.real (Iic b) - μ.real (Iic a) := by
  rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hab) measurableSet_Iic hb]

section LinearOrder

variable [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [FirstCountableTopology α] [OpensMeasurableSpace α] {a : α}

/-- If some `μ (-∞, r)` with `r > a` is finite, then the measure of `(-∞, x)` tends to the
measure of `(-∞, a]` as `x → a⁺`. -/
theorem tendsto_measure_Iio_nhdsGT (hf : ∃ r > a, μ (Iio r) ≠ ∞) :
    Tendsto (fun x => μ (Iio x)) (𝓝[>] a) (𝓝 (μ (Iic a))) := by
  have h : ⋂ r > a, Iio r = Iic a := by
    ext x
    simp only [mem_iInter, mem_Iio, mem_Iic]
    exact ⟨fun h => not_lt.1 fun hx => lt_irrefl x (h x hx), fun h r hr => h.trans_lt hr⟩
  rw [← h]
  exact tendsto_measure_biInter_gt (fun _ _ => measurableSet_Iio.nullMeasurableSet)
    (fun _ _ _ hij => Iio_subset_Iio hij) hf

/-- If some `μ (-∞, r]` with `r > a` is finite, then `x ↦ μ (-∞, x]` is right-continuous
at `a`. -/
theorem tendsto_measure_Iic_nhdsGT (hf : ∃ r > a, μ (Iic r) ≠ ∞) :
    Tendsto (fun x => μ (Iic x)) (𝓝[>] a) (𝓝 (μ (Iic a))) := by
  by_cases hbot : 𝓝[>] a = ⊥
  · rw [hbot]
    exact tendsto_bot
  have h : ⋂ r > a, Iic r = Iic a := by
    ext x
    simp only [mem_iInter, mem_Iic]
    refine ⟨fun h => not_lt.1 fun hx => ?_, fun h r hr => h.trans hr.le⟩
    have hcov : ¬ a ⋖ x := fun hcov => hbot (nhdsGT_eq_bot_iff.2 (.inr ⟨x, hcov⟩))
    obtain ⟨c, hac, hcx⟩ := (not_covBy_iff hx).1 hcov
    exact (h c hac).not_gt hcx
  rw [← h]
  exact tendsto_measure_biInter_gt (fun _ _ => measurableSet_Iic.nullMeasurableSet)
    (fun _ _ _ hij => Iic_subset_Iic.2 hij) hf

/-- If some `μ (-∞, r]` with `r > a` is finite, then the real mass of `(-∞, x]` is a
right-continuous function of `x` at `a`. -/
theorem tendsto_measureReal_Iic_nhdsGT (hf : ∃ r > a, μ (Iic r) ≠ ∞) :
    Tendsto (fun x => μ.real (Iic x)) (𝓝[>] a) (𝓝 (μ.real (Iic a))) := by
  obtain ⟨r, hr, hμr⟩ := hf
  exact (ENNReal.tendsto_toReal (measure_ne_top_of_subset (Iic_subset_Iic.2 hr.le) hμr)).comp
    (tendsto_measure_Iic_nhdsGT ⟨r, hr, hμr⟩)

/-- For a finite measure, the real mass of `(-∞, x)` tends to the real mass of `(-∞, a]` as
`x → a⁺`. -/
theorem tendsto_measureReal_Iio_nhdsGT [IsFiniteMeasure μ] (a : α) :
    Tendsto (fun x => μ.real (Iio x)) (𝓝[>] a) (𝓝 (μ.real (Iic a))) := by
  by_cases h : ∃ r, a < r
  · obtain ⟨r, hr⟩ := h
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_Iio_nhdsGT ⟨r, hr, measure_ne_top μ _⟩)
  · rw [show Ioi a = ∅ from eq_empty_of_forall_notMem fun r hr => h ⟨r, hr⟩, nhdsWithin_empty]
    exact tendsto_bot

/-- For a finite measure, the real mass of `(x, ∞)` tends to the real mass of `[a, ∞)` as
`x → a⁻`. -/
theorem tendsto_measureReal_Ioi_nhdsLT [IsFiniteMeasure μ] (a : α) :
    Tendsto (fun x => μ.real (Ioi x)) (𝓝[<] a) (𝓝 (μ.real (Ici a))) := by
  -- This is `tendsto_measureReal_Iio_nhdsGT` for the order dual `αᵒᵈ`. The statement for `αᵒᵈ`
  -- unfolds to this one by the definition of `OrderDual`: the measurable space of `αᵒᵈ` is that
  -- of `α`, `Iio` and `Iic` of `αᵒᵈ` are `Ioi` and `Ici` of `α`, and `𝓝[>]` is `𝓝[<]`.
  have : @IsFiniteMeasure αᵒᵈ mα μ := ‹IsFiniteMeasure μ›
  exact tendsto_measureReal_Iio_nhdsGT (α := αᵒᵈ) (μ := μ) a

/-- If some `μ (r, a]` with `r < a` is finite, then the measure of `(x, a]` tends to the mass of
the point `a` as `x → a⁻`. -/
theorem tendsto_measure_Ioc_nhdsLT (hf : ∃ r < a, μ (Ioc r a) ≠ ∞) :
    Tendsto (fun x ↦ μ (Ioc x a)) (𝓝[<] a) (𝓝 (μ {a})) := by
  have h : ⋂ r < a, Ioc r a = {a} := by
    ext x
    simp only [mem_iInter, mem_Ioc, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h r hr ↦ ⟨h.symm ▸ hr, h.le⟩⟩
    obtain ⟨r, hr, -⟩ := hf
    exact (h r hr).2.eq_of_not_lt fun hx ↦ lt_irrefl x (h x hx).1
  rw [← h]
  -- The intervals `(x, a]` decrease as `x` increases, so they are monotone in `x : αᵒᵈ`, where
  -- `𝓝[>]` and `r > a` are by definition `𝓝[<]` and `r < a` in `α`.
  exact tendsto_measure_biInter_gt (ι := αᵒᵈ) (s := fun x ↦ Ioc (OrderDual.ofDual x) a)
    (fun _ _ ↦ nullMeasurableSet_Ioc) (fun _ _ _ hij ↦ Ioc_subset_Ioc_left hij) hf

namespace Measure

omit [OpensMeasurableSpace α] in
/-- The cumulative function of an atomless measure is left-continuous, with values in
`ℝ≥0∞`. No finiteness assumption is needed. -/
theorem continuousWithinAt_Iio_measure_Iic (μ : Measure α) [NullSingletonClass μ] (a : α) :
    ContinuousWithinAt (fun x ↦ μ (Iic x)) (Iio a) a := by
  by_cases ha : Order.IsSuccPrelimit a
  swap
  · obtain ⟨b, hb⟩ := Order.not_isSuccPrelimit_iff.1 ha
    rw [ContinuousWithinAt, show 𝓝[Iio a] a = ⊥ from nhdsLT_eq_bot_iff.2 (.inr ⟨b, hb⟩)]
    exact tendsto_bot
  have : IsCountablyGenerated (atTop : Filter (Iio a)) := by
    rw [← comap_coe_Iio_nhdsLT a ha]
    infer_instance
  have hUnion : (⋃ x : Iio a, Iic (x : α)) = Iio a := by
    rw [iUnion_coe_set]
    exact ha.isLUB_Iio.biUnion_Iic_eq_Iio (lt_irrefl a)
  have h := tendsto_measure_iUnion_atTop (μ := μ)
    (s := fun x : Iio a ↦ Iic (x : α)) (fun _ _ h ↦ Iic_subset_Iic.mpr h)
  rw [hUnion, measure_congr Iio_ae_eq_Iic] at h
  exact (tendsto_comp_coe_Iio_atTop ha (f := fun x ↦ μ (Iic x))).mp h

/-- Removing points with infinite original cumulative mass makes the cumulative function
of an atomless measure continuous, with values in `ℝ≥0∞`. No local finiteness is assumed. -/
theorem continuous_cumulative_restrict_lt_top (μ : Measure α) [NullSingletonClass μ] :
    Continuous (fun t ↦ (μ.restrict {s | μ (Iic s) < ∞}) (Iic t)) := by
  let ν := μ.restrict {s | μ (Iic s) < ∞}
  rw [continuous_iff_continuousAt]
  intro t
  refine continuousAt_iff_continuous_left'_right'.mpr
    ⟨ν.continuousWithinAt_Iio_measure_Iic t, ?_⟩
  by_cases hfinite : ∃ u, t < u ∧ μ (Iic u) < ∞
  · -- One finite original tail supplies continuity from above locally.
    obtain ⟨u, htu, hu⟩ := hfinite
    exact tendsto_measure_Iic_nhdsGT (μ := ν)
      ⟨u, htu, ne_top_of_le_ne_top hu.ne (Measure.restrict_le_self _)⟩
  · -- Otherwise the cutoff removes everything strictly to the right of `t`.
    have heq : ∀ x ∈ Ioi t, ν (Iic x) = ν (Iic t) := by
      intro x hx
      simp only [ν, Measure.restrict_apply measurableSet_Iic]
      congr 1
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_ofPred_eq]
      constructor
      · rintro ⟨_, hy⟩
        exact ⟨le_of_not_gt (fun hty ↦ hfinite ⟨y, hty, hy⟩), hy⟩
      · exact fun ⟨hyt, hy⟩ ↦ ⟨hyt.trans hx.le, hy⟩
    exact continuousWithinAt_const.congr (fun x hx ↦ heq x hx) rfl

/-- The cumulative function `t ↦ μ (-∞, t]` of a finite atomless measure is continuous. -/
theorem continuous_measure_Iic (μ : Measure α) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous fun t ↦ μ (Iic t) := by
  simpa only [measure_lt_top, ofPred_true, Measure.restrict_univ] using
    μ.continuous_cumulative_restrict_lt_top

end Measure

/-- If `μ [a, b)` is finite and no point of `[a, b)` has positive mass, then the measure of
`[a, t)` depends continuously on `t ∈ [a, b]`. -/
theorem continuousOn_measure_Ico {b : α} (hfin : μ (Ico a b) ≠ ∞)
    (hatom : ∀ t ∈ Ico a b, μ {t} = 0) : ContinuousOn (fun t ↦ μ (Ico a t)) (Icc a b) := by
  -- The restriction `ν` of `μ` to `[a, b)` is finite and atomless, so its cumulative function is
  -- continuous, and it agrees with `t ↦ μ [a, t)` on `[a, b]`.
  set ν := μ.restrict (Ico a b)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hfin
  have : NullSingletonClass ν := ⟨fun t ↦ by
    rw [Measure.restrict_apply' measurableSet_Ico]
    by_cases ht : t ∈ Ico a b
    · exact measure_mono_null inter_subset_left (hatom t ht)
    · rw [singleton_inter_eq_empty.2 ht, measure_empty]⟩
  refine ν.continuous_measure_Iic.continuousOn.congr fun t ht ↦ ?_
  dsimp only
  rw [← measure_congr (Iio_ae_eq_Iic (μ := ν)), Measure.restrict_apply measurableSet_Iio,
    inter_comm, Ico_inter_Iio, min_eq_right ht.2]

/-- **Intermediate values of an atomless measure along a compact set.** For a measure that vanishes
on singletons, every value from `0` to the real-valued measure of a nonempty compact set `A` is
attained by the part of `A` before some point of `A`. The order need not be dense or complete. If
`A` has infinite measure, its real-valued measure is `0` by convention, and the least point of `A`
has the property. -/
theorem _root_.IsCompact.exists_mem_measureReal_Iio_inter_eq [NullSingletonClass μ] {A : Set α}
    (hA : IsCompact A) (hne : A.Nonempty) {u : ℝ} (hu : 0 ≤ u) (huA : u ≤ μ.real A) :
    ∃ t ∈ A, μ.real (Iio t ∩ A) = u := by
  obtain ⟨m, hm, hmin⟩ := hA.exists_isLeast hne
  have hm0 : Iio m ∩ A = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ (hmin hx.2).not_gt hx.1
  by_cases hfin : μ A = ⊤
  · refine ⟨m, hm, ?_⟩
    rw [hm0, measureReal_empty]
    exact hu.antisymm (huA.trans_eq (by rw [measureReal_def, hfin, ENNReal.toReal_top]))
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hfin
  have hg (t : α) : μ.real (Iic t ∩ A) = μ.real (Iio t ∩ A) :=
    measureReal_congr (Iio_ae_eq_Iic.symm.inter .rfl)
  have hcont : Continuous fun t ↦ μ.real (Iio t ∩ A) := by
    simp only [← hg, ← measureReal_restrict_apply measurableSet_Iic, measureReal_def]
    exact (μ.restrict A).continuous_measure_Iic.ennreal_toReal fun t ↦
      MeasureTheory.measure_ne_top _ _
  obtain ⟨M, hM, hmax⟩ := hA.exists_isGreatest hne
  -- `l` is the last point of `A` with at most `u` before it, `r` the first with at least `u`.
  obtain ⟨l, ⟨hl, hlu⟩, hlmax⟩ := (hA.inter_right (isClosed_Iic.preimage hcont)).exists_isGreatest
    ⟨m, hm, by simpa [hm0] using hu⟩
  obtain ⟨r, ⟨-, hru⟩, hrmin⟩ := (hA.inter_right (isClosed_Ici.preimage hcont)).exists_isLeast
    ⟨M, hM, huA.trans_eq (by
      dsimp only
      rw [← hg, inter_eq_right.2 fun _ hx ↦ mem_Iic.2 (hmax hx)])⟩
  refine ⟨l, hl, le_antisymm hlu (le_trans hru ?_)⟩
  -- No point of `A` lies strictly between `l` and `r`, and `l` itself has measure zero.
  dsimp only
  rw [← hg l]
  refine measureReal_mono (fun x hx ↦ ⟨le_of_not_gt fun hlx ↦ ?_, hx.2⟩)
    (measure_inter_ne_top_of_right_ne_top hfin)
  exact (le_total (μ.real (Iio x ∩ A)) u).elim (fun h ↦ (hlmax ⟨hx.2, h⟩).not_gt hlx)
    fun h ↦ (hrmin ⟨hx.2, h⟩).not_gt hx.1

end LinearOrder

/-- Reflection turns the real mass of an open right tail into that of the opposite left tail. -/
@[simp]
theorem Measure.map_neg_real_Ioi (μ : Measure ℝ) (x : ℝ) :
    (μ.map (fun y ↦ -y)).real (Ioi x) = μ.real (Iio (-x)) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
  congr 1
  ext y
  simp

/-- Symmetric intervals growing at any positive rate exhaust a finite measure on the real line.
Their real masses therefore tend to the total real mass. -/
theorem Measure.tendsto_measureReal_Icc_neg_mul_atTop (μ : Measure ℝ) [IsFiniteMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ μ.real (Icc (-(δ * x)) (δ * x))) atTop (𝓝 (μ.real univ)) := by
  have hcover : (⋃ x : ℝ, Icc (-x) x) = univ := by
    rw [iUnion_eq_univ_iff]
    intro x
    exact ⟨|x|, neg_abs_le x, le_abs_self x⟩
  have hm := tendsto_measure_iUnion_atTop
    (μ := μ) (fun x y (hxy : x ≤ y) ↦ Icc_subset_Icc (neg_le_neg hxy) hxy)
  rw [hcover] at hm
  exact ((ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp hm).comp
    (tendsto_id.const_mul_atTop hδ)

/-- The real mass of the open right tail `(x, ∞)` of a measure tends to `0` at `+∞`. If every
right tail has infinite mass, the real mass is `0` by convention. -/
theorem Measure.tendsto_measureReal_Ioi_atTop {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIicTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [(atTop : Filter α).IsCountablyGenerated] (μ : Measure α) :
    Tendsto (fun x : α ↦ μ.real (Ioi x)) atTop (𝓝 0) := by
  by_cases h : ∃ a, μ (Ioi a) ≠ ∞
  · obtain ⟨a, ha⟩ := h
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun x : α ↦ Ioi x)
      (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) (fun _ _ hab ↦ Ioi_subset_Ioi hab)
      ⟨a, ha⟩
    rw [Set.eq_empty_of_forall_notMem (s := ⋂ x : α, Ioi x) fun y hy ↦
      lt_irrefl y (mem_iInter.1 hy y), measure_empty] at h
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  · push Not at h
    simpa [measureReal_def, h] using tendsto_const_nhds

/-- For a nonpositive exponent `α`, the weighted real mass `x ^ α * μ.real (Ioi x)` of the right
tail of a measure on `ℝ` tends to `0`. As in `tendsto_measureReal_Ioi_atTop`, infinite right
tails have real mass `0` by convention. -/
theorem Measure.tendsto_rpow_mul_measureReal_Ioi_of_nonpos (μ : Measure ℝ)
    {α : ℝ} (hα : α ≤ 0) :
    Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (μ.tendsto_measureReal_Ioi_atTop)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx α) measureReal_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    calc x ^ α * μ.real (Ioi x) ≤ 1 * μ.real (Ioi x) := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos hx hα
      _ = μ.real (Ioi x) := one_mul _

namespace Measure

/-- A measure on `ℝ` whose unit windows `[a, a + 1]` have mass at most `C` gives every window
`[a, a + n]` of natural length `n` mass at most `(n + 1) * C`. -/
theorem measure_Icc_add_natCast_le {η : Measure ℝ} {C : ℝ≥0∞}
    (hC : ∀ a : ℝ, η (Icc a (a + 1)) ≤ C) (a : ℝ) (n : ℕ) :
    η (Icc a (a + n)) ≤ (n + 1) * C := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, zero_add, one_mul]
    exact (measure_mono (Icc_subset_Icc_right (by linarith))).trans (hC a)
  | succ n ih =>
    calc η (Icc a (a + (n + 1 : ℕ)))
        ≤ η (Icc a (a + n) ∪ Icc (a + n) (a + n + 1)) := by
          refine measure_mono fun x hx ↦ ?_
          push_cast at hx
          rcases le_total x (a + n) with h | h
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨h, by linarith [hx.2]⟩
      _ ≤ (n + 1) * C + C := (measure_union_le _ _).trans (add_le_add ih (hC _))
      _ = ((n + 1 : ℕ) + 1) * C := by push_cast; ring

/-- A measure on `ℝ` with uniformly bounded mass on unit windows is locally finite. -/
theorem isLocallyFiniteMeasure_of_measure_Icc_add_one_le {η : Measure ℝ} {C : ℝ≥0}
    (hC : ∀ a : ℝ, η (Icc a (a + 1)) ≤ C) : IsLocallyFiniteMeasure η :=
  ⟨fun x ↦ ⟨Icc (x - 2⁻¹) (x - 2⁻¹ + 1), Icc_mem_nhds (by linarith) (by linarith),
    (hC _).trans_lt ENNReal.coe_lt_top⟩⟩

/-- For a finite measure on `ℕ`, moving the cut of `A` from `k` to `k + 1` adds the mass of
`A ∩ {k}`. -/
theorem measureReal_inter_Iio_add_one (μ : Measure ℕ) [IsFiniteMeasure μ] (A : Set ℕ) (k : ℕ) :
    μ.real (A ∩ Iio (k + 1)) = μ.real (A ∩ Iio k) + μ.real (A ∩ {k}) := by
  rw [← measureReal_union (Set.disjoint_left.2 fun n h₁ h₂ ↦ by
    simp only [mem_inter_iff, mem_Iio, mem_singleton_iff] at h₁ h₂; omega) .of_discrete]
  congr 1
  ext n
  simp only [mem_inter_iff, mem_Iio, mem_union, mem_singleton_iff]
  grind

/-- For a finite measure on `ℕ`, moving the cut from `k` to `k + 1` adds the mass of `{k}`. -/
theorem measureReal_Iio_add_one (μ : Measure ℕ) [IsFiniteMeasure μ] (k : ℕ) :
    μ.real (Iio (k + 1)) = μ.real (Iio k) + μ.real {k} := by
  simpa using measureReal_inter_Iio_add_one μ univ k

section SingletonAddIoi

variable {α : Type*} [PartialOrder α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- On a partial order with measurable singletons, the closed upper ray at `a` splits off its least
point: `μ [a, ∞) = μ {a} + μ (a, ∞)`. -/
theorem measure_Ici_eq_singleton_add_Ioi (μ : Measure α) (a : α) :
    μ (Ici a) = μ {a} + μ (Ioi a) := by
  rw [← Ioi_union_left, measure_union (disjoint_singleton_right.2 (lt_irrefl a))
    (measurableSet_singleton a), add_comm]

/-- On a partial order with measurable singletons, the closed upper ray at `a`, if it has finite
measure, splits off its least point: `μ.real [a, ∞) = μ.real {a} + μ.real (a, ∞)`. -/
theorem measureReal_Ici_eq_singleton_add_Ioi (μ : Measure α) (a : α)
    (h : μ (Ici a) ≠ ∞ := by finiteness) :
    μ.real (Ici a) = μ.real {a} + μ.real (Ioi a) := by
  rw [measure_Ici_eq_singleton_add_Ioi, ENNReal.add_ne_top] at h
  rw [measureReal_def, measure_Ici_eq_singleton_add_Ioi, ENNReal.toReal_add h.1 h.2,
    measureReal_def, measureReal_def]

end SingletonAddIoi

/-- On a linear order without a greatest element in which `atTop` is countably generated (that is,
with a countable cofinal subset), suppose that the rays `(-∞, x]` are closed and that open sets are
measurable, so that these rays are measurable. Then a measure that is finite on some `(b, ∞)` can be
changed on some `(-∞, x₁]` into a probability measure without mass on a given `(-∞, a]`: the two
agree on all subsets of `(x₁, ∞)`. The measure may be infinite on `(-∞, b]`. -/
theorem exists_isProbabilityMeasure_forall_subset_Ioi {α : Type*} [LinearOrder α] [NoMaxOrder α]
    [TopologicalSpace α] [ClosedIicTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [(atTop : Filter α).IsCountablyGenerated] (μ : Measure α) (hfin : ∃ b, μ (Ioi b) ≠ ∞) (a : α) :
    ∃ F : Measure α, IsProbabilityMeasure F ∧ F (Iic a) = 0 ∧
      ∃ x₁ : α, ∀ s ⊆ Ioi x₁, F s = μ s := by
  have : Nonempty α := ⟨a⟩
  obtain ⟨b, hb⟩ := hfin
  obtain ⟨x₁, hμ, hx₁, hbx⟩ := ((μ.tendsto_measureReal_Ioi_atTop.eventually_le_const one_pos).and
    ((eventually_gt_atTop a).and (eventually_ge_atTop b))).exists
  rw [measureReal_def, ← ENNReal.toReal_one, ENNReal.toReal_le_toReal
    (measure_ne_top_of_subset (Ioi_subset_Ioi hbx) hb) ENNReal.one_ne_top] at hμ
  -- Replace the mass of `(-∞, x₁]` by a point mass at `x₁`.
  refine ⟨μ.restrict (Ioi x₁) + (1 - μ (Ioi x₁)) • .dirac x₁, ⟨?_⟩, ?_, x₁, fun s hs ↦ ?_⟩
  · simp [add_tsub_cancel_of_le hμ]
  · have hdisj : Iic a ∩ Ioi x₁ = ∅ := (Iic_disjoint_Ioi hx₁.le).inter_eq
    simp [Measure.restrict_apply measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic,
      hdisj, hx₁]
  · have hdirac : Measure.dirac x₁ s = 0 :=
      measure_mono_null hs (by simp [Measure.dirac_apply' _ measurableSet_Ioi])
    simp [Measure.restrict_eq_self μ hs, hdirac]

end Measure

end MeasureTheory
