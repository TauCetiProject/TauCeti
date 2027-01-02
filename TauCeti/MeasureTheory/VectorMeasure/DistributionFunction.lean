/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Topology.Order.LeftRightLim
import TauCeti.Topology.Order.SequentialLimit

/-!
# Distribution functions of vector measures

The distribution function of a vector measure `ν` on a linear order is `x ↦ ν (Iic x)`. This file
shows that it is right-continuous, that it tends to `ν (Iio a)` along `𝓝[<] a`, and that its
variation on `[a, b]` is at most the variation of `ν` on `(a, b]`.

The order need not be dense, so `ℕ` and finite chains are allowed. When `a` is isolated from the
left, for instance when it has a predecessor, `𝓝[<] a` is the trivial filter and the limit along it
carries no information; `ν (Iio a)` is the left limit of the distribution function only when
`𝓝[<] a` is nontrivial.

The one-sided limits are proved for a first-countable topology with closed principal rays (for
instance a first-countable order topology) whose open sets are measurable; the limits from the left
only need the rays `Iic x` to be closed. The limit along the type `Iio a` needs an order topology
instead of closed rays. They need no assumption on the variation of `ν`: countable
additivity along monotone sequences is enough.

## Main results

* `MeasureTheory.VectorMeasure.continuousWithinAt_Ioi_apply_Iic`: the distribution function is
  right-continuous.
* `MeasureTheory.VectorMeasure.tendsto_apply_Iic_nhdsLT`: it tends to `ν (Iio a)` along
  `𝓝[<] a`.
* `MeasureTheory.VectorMeasure.tendsto_apply_Iic_coe_Iio_atTop`: it tends to `ν (Iio a)` along the
  times before `a`, also when `a` is isolated from the left.
* `MeasureTheory.VectorMeasure.tendsto_apply_Ioc_nhdsLT`: `ν (x, a]` tends to `ν {a}` as `x`
  increases to `a`.
* `MeasureTheory.VectorMeasure.eVariationOn_Icc_le_variation_Ioc`: a function whose increments on
  `[a, b]` are the values of `ν` on intervals has variation on `[a, b]` at most `|ν| (a, b]`.
* `MeasureTheory.VectorMeasure.eVariationOn_apply_Iic_Icc_le`,
  `MeasureTheory.VectorMeasure.eVariationOn_apply_Iic_le`: the variation of the distribution
  function on `[a, b]`, and on any set.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/VectorMeasure.lean` by Rémy Degenne, declarations
`apply_Iic_sub_apply_Iic`, `apply_Iio_sub_apply_Iic`, `continuousWithinAt_Ioi_apply_Iic`,
`tendsto_apply_Iic_nhdsLT`, `eVariationOn_apply_Iic_Icc_le` and `eVariationOn_apply_Iic_le`. The
two limits are proved there for measures of finite variation; the proofs here are different.
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory.VectorMeasure

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [MeasurableSpace α]

section Increments

variable [ClosedIicTopology α] [OpensMeasurableSpace α]

/-- The distribution function `x ↦ ν (Iic x)` of a vector measure tends to `ν (Iio a)` from the
left of `a`. The values of `ν` need not have additive inverses. -/
theorem tendsto_apply_Iic_nhdsLT [FirstCountableTopology α] {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] [T2Space M] (ν : VectorMeasure α M) (a : α) :
    Tendsto (fun x ↦ ν (Iic x)) (𝓝[<] a) (𝓝 (ν (Iio a))) := by
  refine TauCeti.tendsto_nhdsLT_of_forall_monotone fun u hu hu_lt hu_lim ↦ ?_
  have hU : ⋃ n, Iic (u n) = Iio a := by
    rw [← biUnion_range, (IsLUB.range_of_tendsto (fun n ↦ (hu_lt n).le) hu_lim).biUnion_Iic_eq_Iio
      fun ⟨n, hn⟩ ↦ (hu_lt n).ne hn]
  rw [← hU]
  exact tendsto_vectorMeasure_iUnion_atTop_nat hu.Iic fun _ ↦ measurableSet_Iic

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M] {ν : VectorMeasure α M}
  {a b : α}

/-- The increment of the distribution function of `ν` between `a ≤ b` is `ν (a, b]`. -/
theorem apply_Iic_sub_apply_Iic (hab : a ≤ b) : ν (Iic b) - ν (Iic a) = ν (Ioc a b) := by
  rw [← of_sdiff measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.2 hab), Iic_sdiff_Iic]

/-- The mass of `(x, a]` tends to the mass of `{a}` as `x` tends to `a` from the left. -/
theorem tendsto_apply_Ioc_nhdsLT [FirstCountableTopology α] [ContinuousSub M]
    (ν : VectorMeasure α M) (a : α) :
    Tendsto (fun x ↦ ν (Ioc x a)) (𝓝[<] a) (𝓝 (ν {a})) := by
  refine TauCeti.tendsto_nhdsLT_of_forall_monotone fun u hu hu_lt hu_lim ↦ ?_
  have hI : ⋂ n, Ioc (u n) a = {a} :=
    eq_singleton_iff_unique_mem.2 ⟨mem_iInter.2 fun n ↦ ⟨hu_lt n, le_rfl⟩, fun x hx ↦
      (mem_iInter.1 hx 0).2.antisymm (le_of_tendsto' hu_lim fun n ↦ (mem_iInter.1 hx n).1.le)⟩
  rw [← hI]
  exact tendsto_vectorMeasure_iInter_atTop_nat (hu.Ioc antitone_const) fun _ ↦ measurableSet_Ioc

omit [ClosedIicTopology α] in
/-- The distribution function `x ↦ ν (Iic x)` of a vector measure tends to `ν (Iio a)` as `x`
increases along the type `Iio a` of times before `a`. When `a` has a predecessor, the limit is
reached at that predecessor, whereas the limit along `𝓝[<] a` of `tendsto_apply_Iic_nhdsLT` carries
no information. -/
theorem tendsto_apply_Iic_coe_Iio_atTop [OrderTopology α] [FirstCountableTopology α] {M : Type*}
    [AddCommMonoid M] [TopologicalSpace M] [T2Space M] (ν : VectorMeasure α M) (a : α) :
    Tendsto (fun x : Iio a ↦ ν (Iic x.val)) atTop (𝓝 (ν (Iio a))) := by
  by_cases hcov : ∃ b, b ⋖ a
  · obtain ⟨b, hb⟩ := hcov
    rw [congrArg ν hb.Iio_eq]
    exact hb.tendsto_coe_Iio_atTop fun x ↦ ν (Iic x)
  · exact (tendsto_comp_coe_Iio_atTop (not_exists.1 hcov)).2 (tendsto_apply_Iic_nhdsLT ν a)

variable [ClosedIciTopology α]

/-- For `a < b`, the difference of `ν (-∞, b)` and `ν (-∞, a]` is `ν (a, b)`. -/
theorem apply_Iio_sub_apply_Iic (hab : a < b) : ν (Iio b) - ν (Iic a) = ν (Ioo a b) := by
  rw [← of_sdiff measurableSet_Iic measurableSet_Iio (Iic_subset_Iio.2 hab), Iio_sdiff_Iic]

variable [FirstCountableTopology α] [ContinuousSub M]

/-- The distribution function `x ↦ ν (Iic x)` of a vector measure is right-continuous. -/
theorem continuousWithinAt_Ioi_apply_Iic (ν : VectorMeasure α M) (a : α) :
    ContinuousWithinAt (fun x ↦ ν (Iic x)) (Ioi a) a := by
  refine TauCeti.tendsto_nhdsGT_of_forall_antitone fun u hu hu_gt hu_lim ↦ ?_
  beta_reduce
  have hI : ⋂ n, Iic (u n) = Iic a := by
    simpa only [compl_iUnion, compl_Ioi] using
      congrArg compl (IsGLB.range_of_tendsto (fun n ↦ (hu_gt n).le) hu_lim).iUnion_Ioi_eq
  rw [← hI]
  exact tendsto_vectorMeasure_iInter_atTop_nat hu.Iic fun _ ↦ measurableSet_Iic

end Increments

section Variation

variable [ClosedIicTopology α] [OpensMeasurableSpace α] {E : Type*} [NormedAddCommGroup E]

/-- If the increments of `F` on `[a, b]` are the values of the vector measure `ν` on the intervals
`(x, y]`, then the variation of `F` on `[a, b]` is at most the variation of `ν` on `(a, b]`. -/
theorem eVariationOn_Icc_le_variation_Ioc {ν : VectorMeasure α E} {F : α → E} {a b : α}
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ν (Ioc x y) = F y - F x) :
    eVariationOn F (Icc a b) ≤ ν.variation (Ioc a b) := by
  refine iSup_le fun ⟨n, u, u_mono, u_mem⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))
    _ ≤ ∑ i ∈ Finset.range n, ν.variation (Ioc (u i) (u (i + 1))) := by
      gcongr with i
      rw [eDist_eq_eNorm_sub, ← h _ (u_mem i) _ (u_mem (i + 1)) (u_mono i.le_succ)]
      exact eNorm_measure_le_variation _ _
    _ = ν.variation (⋃ i ∈ Finset.range n, Ioc (u i) (u (i + 1))) :=
      (measure_biUnion_finset (u_mono.pairwise_disjoint_on_Ioc_succ.set_pairwise _)
        fun _ _ ↦ measurableSet_Ioc).symm
    _ ≤ ν.variation (Ioc a b) :=
      measure_mono (iUnion₂_subset fun i _ ↦ Ioc_subset_Ioc (u_mem i).1 (u_mem (i + 1)).2)

/-- The variation on `[a, b]` of the distribution function `x ↦ ν (Iic x)` is at most the variation
of `ν` on `(a, b]`. -/
theorem eVariationOn_apply_Iic_Icc_le (ν : VectorMeasure α E) (a b : α) :
    eVariationOn (fun x ↦ ν (Iic x)) (Icc a b) ≤ ν.variation (Ioc a b) :=
  eVariationOn_Icc_le_variation_Ioc fun _ _ _ _ hxy ↦ (apply_Iic_sub_apply_Iic hxy).symm

/-- The variation of the distribution function `x ↦ ν (Iic x)` on any set is at most the total
variation of `ν`. In particular the distribution function of a vector measure of finite variation
has bounded variation. -/
theorem eVariationOn_apply_Iic_le (ν : VectorMeasure α E) (s : Set α) :
    eVariationOn (fun x ↦ ν (Iic x)) s ≤ ν.variation univ := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  exact iSup_le fun p ↦ iSup_le fun _ ↦ (eVariationOn.mono _ inter_subset_right).trans
    ((ν.eVariationOn_apply_Iic_Icc_le _ _).trans (measure_mono (subset_univ _)))

end Variation

end MeasureTheory.VectorMeasure
