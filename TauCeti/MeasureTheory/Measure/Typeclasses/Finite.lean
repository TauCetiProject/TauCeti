/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Criteria and interval bounds for locally finite measures

In an order with a least element whose closed intervals are compact, such as `ℝ≥0` or `ℕ`, a
locally finite measure gives finite mass to each interval `Iic a = Icc ⊥ a`. Dually, with a
greatest element, it gives finite mass to each `Ici a`. These complement Mathlib's
`MeasureTheory.measure_Icc_lt_top`. In an order whose closed intervals are compact, measures finite
on compact sets have finite restrictions to bounded left-open, right-closed intervals and, if there
is a least (greatest) element, to closed initial (final) intervals.

A compact exhaustion also gives a countable criterion for local finiteness and for finiteness
on compact sets. This criterion is useful when checking these properties simultaneously
almost surely for a random measure. A continuous, strictly positive integrable real function
also forces the measure to be locally finite. A nonzero measure on a σ-compact space charges a
compact set, with positive finite mass when the measure is finite on compact sets.

A sum of two locally finite measures is locally finite. Finiteness on compact sets passes to
natural multiples and to smaller measures, a sum of two measures is finite on compact sets
exactly when both summands are, and multiplication by a nonzero nonnegative real both preserves
and reflects it.
Finiteness on compact sets is also local: it suffices to check it on the compact subsets of each
set of an open cover.

For an arbitrary measure, the points near which it is finite form an open set, and a set of such
points in a second countable space is covered by countably many open sets of finite mass.

In a pseudometric space, a measure carried by a compact set is finite as soon as the closed balls
of some fixed radius centred in that set have finite mass, in particular under a growth bound
`C rᵅ` on those balls.

## Main results

* `MeasureTheory.measure_Iic_lt_top`
* `MeasureTheory.measure_Ici_lt_top`
* `MeasureTheory.Measure.isLocallyFiniteMeasure_of_measure_Iic_lt_top`
* `MeasureTheory.Measure.isLocallyFiniteMeasure_of_measure_Ici_lt_top`
* `MeasureTheory.Measure.isLocallyFiniteMeasure_of_forall_measure_ball_ne_top`: a measure on a
  pseudometric space that is finite on the balls of some fixed radius is locally finite.
* `MeasureTheory.IsLocallyFiniteMeasure.add`: a sum of locally finite measures is locally finite.
* `MeasureTheory.isFiniteMeasureOnCompacts_of_le`: finiteness on compact sets passes to smaller
  measures.
* `MeasureTheory.Measure.isLocallyFiniteMeasure_of_measure_closedBall_lt_top`: a measure on a
  pseudometric space is locally finite if the closed balls about one point have finite mass.
* `MeasureTheory.isFiniteMeasureOnCompacts_add_iff`: a sum is finite on compact sets if and only
  if both summands are.
* `MeasureTheory.isFiniteMeasureOnCompacts_smul_nnreal_iff`: scaling by a nonzero scalar
  preserves and reflects finiteness on compact sets.
* `MeasureTheory.isFiniteMeasureOnCompacts_of_iUnion_eq_univ`: a measure finite on the compact
  subsets of each set of an open cover is finite on compact sets.
* `MeasureTheory.Measure.isOpen_setOf_finiteAt_nhds`: the set of points near which a measure is
  finite is open.
* `MeasureTheory.Measure.exists_countable_isOpen_measure_lt_top_cover`: a set of points near which
  a measure is finite is covered by countably many open sets of finite mass.
* `IsCompact.isFiniteMeasure_of_measure_closedBall_lt_top`: a measure carried by a compact set
  whose balls of a fixed radius centred in it have finite mass is finite.
* `IsCompact.isFiniteMeasure_of_measure_closedBall_le`: the same under a growth bound `C rᵅ` on
  the balls centred in the carrier.
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-- A nonzero measure on a σ-compact space gives nonzero mass to some compact set. -/
theorem Measure.exists_isCompact_measure_ne_zero {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [SigmaCompactSpace α] (μ : Measure α) (hμ : μ ≠ 0) :
    ∃ K, IsCompact K ∧ μ K ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_pos_measure_of_cover (iUnion_compactCovering α) hμ
  exact ⟨compactCovering α n, isCompact_compactCovering α n, hn.ne'⟩

section CompactIntervals

variable {α : Type*} [Preorder α] [TopologicalSpace α] [CompactIccSpace α]
  [MeasurableSpace α]

/-- In an order whose closed intervals are compact, a measure finite on compact sets is finite on
each bounded left-open, right-closed interval. -/
instance Measure.isFiniteMeasure_restrict_Ioc (μ : Measure α) [IsFiniteMeasureOnCompacts μ]
    (a b : α) : IsFiniteMeasure (μ.restrict (Ioc a b)) :=
  ⟨by simpa using
    (measure_mono Ioc_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ := μ))⟩

/-- In an order with a least element whose closed intervals are compact, a measure finite on compact
sets is finite on each closed initial interval. -/
instance Measure.isFiniteMeasure_restrict_Iic [OrderBot α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] (a : α) : IsFiniteMeasure (μ.restrict (Iic a)) :=
  ⟨by simpa [← Icc_bot] using isCompact_Icc.measure_lt_top (μ := μ)⟩

/-- In an order with a greatest element whose closed intervals are compact, a measure finite on
compact sets is finite on each closed final interval. -/
instance Measure.isFiniteMeasure_restrict_Ici [OrderTop α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] (a : α) : IsFiniteMeasure (μ.restrict (Ici a)) :=
  ⟨by simpa [← Icc_top] using isCompact_Icc.measure_lt_top (μ := μ)⟩

end CompactIntervals

/-- A measure on a linearly ordered space is locally finite if every closed initial interval
has finite mass and strict lower rays are open. -/
theorem Measure.isLocallyFiniteMeasure_of_measure_Iic_lt_top {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] [MeasurableSpace α] (μ : Measure α)
    (hfin : ∀ t : α, μ (Iic t) < ∞) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun t ↦ ?_⟩
  by_cases ht : ∃ u, t < u
  · obtain ⟨u, hu⟩ := ht
    exact ⟨Iic u, Iic_mem_nhds hu, hfin u⟩
  · exact ⟨Iic t, Filter.mem_of_superset Filter.univ_mem
      (fun u _ ↦ le_of_not_gt (fun hu ↦ ht ⟨u, hu⟩)), hfin t⟩

/-- A measure on a linearly ordered space is locally finite if every closed final interval
has finite mass and strict upper rays are open. -/
theorem Measure.isLocallyFiniteMeasure_of_measure_Ici_lt_top {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIicTopology α] [MeasurableSpace α] (μ : Measure α)
    (hfin : ∀ t : α, μ (Ici t) < ∞) : IsLocallyFiniteMeasure μ :=
  μ.isLocallyFiniteMeasure_of_measure_Iic_lt_top (α := αᵒᵈ) hfin

/-- A measure on a pseudometric space is locally finite if all closed balls of positive radius about
one point have finite mass. -/
theorem Measure.isLocallyFiniteMeasure_of_measure_closedBall_lt_top {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) {x₀ : X}
    (hfin : ∀ r, 0 < r → μ (Metric.closedBall x₀ r) < ∞) : IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨Metric.closedBall x₀ (dist x x₀ + 1),
    Metric.closedBall_mem_nhds_of_mem (Metric.mem_ball.2 (lt_add_one _)), hfin _ (by positivity)⟩⟩

/-- A measure admitting a continuous, strictly positive integrable real function is locally
finite. No compatibility between the topology and the measurable structure is required. -/
theorem Measure.isLocallyFiniteMeasure_of_integrable_of_continuous {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) (hμ : Integrable f μ) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  refine ⟨{y | f x / 2 < f y}, ?_, ?_⟩
  · exact (isOpen_lt continuous_const hf).mem_nhds (by
      simp only [mem_ofPred_eq]
      exact half_lt_self (hpos x))
  · exact hμ.measure_gt_lt_top (half_pos (hpos x))

/-- Scaling a locally finite measure by a finite extended nonnegative scalar preserves
local finiteness. -/
instance isLocallyFiniteMeasureSMulCoeNNReal {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (μ : Measure α) [IsLocallyFiniteMeasure μ] (c : ℝ≥0) :
    IsLocallyFiniteMeasure ((c : ℝ≥0∞) • μ) :=
  μ.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top

/-- The sum of two locally finite measures is locally finite. -/
instance IsLocallyFiniteMeasure.add {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ ν : Measure α) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    IsLocallyFiniteMeasure (μ + ν) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, hμU⟩ := μ.finiteAt_nhds x
  obtain ⟨W, hW, hνW⟩ := ν.finiteAt_nhds x
  refine ⟨U ∩ W, Filter.inter_mem hU hW, ?_⟩
  rw [add_apply]
  exact ENNReal.add_lt_top.mpr ⟨(measure_mono inter_subset_left).trans_lt hμU,
    (measure_mono inter_subset_right).trans_lt hνW⟩

/-- The sum of two measures that are finite on compact sets is finite on compact sets. -/
instance IsFiniteMeasureOnCompacts.add {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] :
    IsFiniteMeasureOnCompacts (μ + ν) :=
  ⟨fun _ hK ↦ by simp [hK.measure_lt_top]⟩

/-- A natural multiple of a measure that is finite on compact sets is finite on compact sets. -/
instance IsFiniteMeasureOnCompacts.nsmul {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasureOnCompacts μ] (n : ℕ) :
    IsFiniteMeasureOnCompacts (n • μ) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  exact IsFiniteMeasureOnCompacts.smul μ (ENNReal.natCast_ne_top n)

/-- A measure below a measure that is finite on compact sets is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_of_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} (ν : Measure α) [IsFiniteMeasureOnCompacts ν] (h : μ ≤ ν) :
    IsFiniteMeasureOnCompacts μ :=
  ⟨fun _ hK ↦ (h _).trans_lt hK.measure_lt_top⟩

/-- A sum of two measures is finite on compact sets if and only if both summands are. -/
theorem isFiniteMeasureOnCompacts_add_iff {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ ν : Measure α} :
    IsFiniteMeasureOnCompacts (μ + ν) ↔ IsFiniteMeasureOnCompacts μ ∧ IsFiniteMeasureOnCompacts ν :=
  ⟨fun _ ↦ ⟨isFiniteMeasureOnCompacts_of_le (μ + ν) (Measure.le_add_right le_rfl),
    isFiniteMeasureOnCompacts_of_le (μ + ν) (Measure.le_add_left le_rfl)⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Scaling by a nonzero nonnegative real preserves and reflects finiteness on compact sets. -/
theorem isFiniteMeasureOnCompacts_smul_nnreal_iff {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} {c : ℝ≥0} (hc : c ≠ 0) :
    IsFiniteMeasureOnCompacts (c • μ) ↔ IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  simpa [smul_smul, inv_mul_cancel₀ hc] using IsFiniteMeasureOnCompacts.smul_nnreal (c • μ) c⁻¹

/-- A measure that is finite on the compact subsets of each set of an open cover is finite on
compact sets. -/
theorem isFiniteMeasureOnCompacts_of_iUnion_eq_univ {α ι : Type*} [TopologicalSpace α] [R1Space α]
    [MeasurableSpace α] {μ : Measure α} {V : ι → Set α} (hVo : ∀ i, IsOpen (V i))
    (hVu : ⋃ i, V i = univ) (hfin : ∀ i K, IsCompact K → K ⊆ V i → μ K < ∞) :
    IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVo (hVu ▸ subset_univ K)
  obtain ⟨K', hK'c, hK'V, rfl⟩ := hK.finite_compact_cover t V (fun i _ ↦ hVo i) ht
  exact (measure_biUnion_finset_le t K').trans_lt (ENNReal.sum_lt_top.2 fun i _ ↦
    hfin i _ (hK'c i) (hK'V i))

variable {α : Type*} [Preorder α] [TopologicalSpace α] [CompactIccSpace α]
  {m : MeasurableSpace α} {μ : Measure α} [IsLocallyFiniteMeasure μ] {a : α}

/-- A locally finite measure gives finite mass to `Iic a` in an order with a least element whose
closed intervals are compact. -/
theorem measure_Iic_lt_top [OrderBot α] : μ (Iic a) < ∞ := by
  rw [← Icc_bot]
  exact measure_Icc_lt_top

/-- A locally finite measure gives finite mass to `Ici a` in an order with a greatest element
whose closed intervals are compact. -/
theorem measure_Ici_lt_top [OrderTop α] : μ (Ici a) < ∞ := by
  rw [← Icc_top]
  exact measure_Icc_lt_top

end MeasureTheory

namespace MeasureTheory.Measure

open Filter TopologicalSpace
open scoped Topology

/-- The set of points near which a measure is finite is open. -/
theorem isOpen_setOf_finiteAt_nhds {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : IsOpen {x | μ.FiniteAtFilter (𝓝 x)} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨s, hs, hμs⟩ ↦
    mem_of_superset (eventually_mem_nhds_iff.2 hs) fun _ hy ↦ ⟨s, hy, hμs⟩

/-- If `μ` is finite near every point of `s`, then `s` is covered by countably many open sets of
finite mass. -/
theorem exists_countable_isOpen_measure_lt_top_cover {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (h : ∀ x ∈ s, μ.FiniteAtFilter (𝓝 x)) :
    ∃ T : Set (Set X), T.Countable ∧ (∀ G ∈ T, IsOpen G ∧ μ G < ∞) ∧ s ⊆ ⋃₀ T := by
  obtain ⟨T, hT, hTS, hTU⟩ := isOpen_sUnion_countable {G : Set X | IsOpen G ∧ μ G < ∞}
    fun G hG ↦ hG.1
  refine ⟨T, hT, hTS, fun x hx ↦ hTU ▸ ?_⟩
  obtain ⟨U, hU, hμU⟩ := h x hx
  obtain ⟨G, hGU, hG, hxG⟩ := mem_nhds_iff.1 hU
  exact ⟨G, ⟨hG, (measure_mono hGU).trans_lt hμU⟩, hxG⟩

end MeasureTheory.Measure

namespace MeasureTheory.Measure

open Metric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- A measure that is finite on the balls of some fixed radius `r > 0` is locally finite. -/
theorem isLocallyFiniteMeasure_of_forall_measure_ball_ne_top {r : ℝ} (hr : 0 < r)
    (hfin : ∀ x : X, μ (ball x r) ≠ ∞) : IsLocallyFiniteMeasure μ :=
  ⟨fun x => ⟨ball x r, ball_mem_nhds x hr, (hfin x).lt_top⟩⟩

end MeasureTheory.Measure

namespace CompactExhaustion

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Local finiteness can be tested on the countably many sets of a compact exhaustion. -/
theorem isLocallyFiniteMeasure_iff (K : CompactExhaustion X) (μ : Measure X) :
    IsLocallyFiniteMeasure μ ↔ ∀ n, μ (K n) < ∞ := by
  refine ⟨fun _ n => (K.isCompact n).measure_lt_top, fun h => ⟨fun x => ?_⟩⟩
  obtain ⟨n, hn⟩ := K.exists_mem_nhds x
  exact ⟨K n, hn, h n⟩

/-- Finiteness on compact sets can be tested on any compact exhaustion. -/
theorem isFiniteMeasureOnCompacts_iff (K : CompactExhaustion X) (μ : Measure X) :
    IsFiniteMeasureOnCompacts μ ↔ ∀ n, μ (K n) < ∞ := by
  refine ⟨fun _ n => (K.isCompact n).measure_lt_top, fun h => ⟨fun s hs => ?_⟩⟩
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hs
  exact (measure_mono hn).trans_lt (h n)

end CompactExhaustion

namespace IsCompact

open MeasureTheory Metric
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- A measure carried by a compact set `s` whose closed balls of some radius `R > 0` centred in
`s` have finite mass is finite. -/
theorem isFiniteMeasure_of_measure_closedBall_lt_top {s : Set X} (hs : IsCompact s)
    (hμ : μ sᶜ = 0) {R : ℝ} (hR : 0 < R) (hball : ∀ x ∈ s, μ (closedBall x R) < ⊤) :
    IsFiniteMeasure μ := by
  refine ⟨?_⟩
  rw [← measure_congr (ae_eq_univ.2 hμ)]
  exact hs.measure_lt_top_of_nhdsWithin fun x hx ↦
    ⟨closedBall x R, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hR), hball x hx⟩

/-- A measure carried by a compact set `s` whose closed balls centred in `s` of radius
`0 < r ≤ R` have mass at most `C rᵅ`, with `C < ∞`, is finite. -/
theorem isFiniteMeasure_of_measure_closedBall_le {s : Set X} (hs : IsCompact s) (hμ : μ sᶜ = 0)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {α R : ℝ} (hR : 0 < R)
    (hball : ∀ x ∈ s, ∀ r, 0 < r → r ≤ R → μ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α)) :
    IsFiniteMeasure μ :=
  hs.isFiniteMeasure_of_measure_closedBall_lt_top hμ hR fun x hx ↦
    (hball x hx R hR le_rfl).trans_lt (ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top)

end IsCompact
