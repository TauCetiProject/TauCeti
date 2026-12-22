/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Topology.Order.SequentialLimit

/-!
# Distribution functions of vector measures

The distribution function of a vector measure `ν` on a linear order is `x ↦ ν (Iic x)`. This file
shows that it is right-continuous, that it tends to `ν (Iio a)` along `𝓝[<] a`, and that its
variation on `[a, b]` is at most the variation of `ν` on `(a, b]`. It also shows that a vector
measure is determined by its values on the intervals `(a, b]` and on the bottom element, if any.

The order need not be dense, so `ℕ` and finite chains are allowed. When `a` is isolated from the
left, for instance when it has a predecessor, `𝓝[<] a` is the trivial filter and the limit along it
carries no information; `ν (Iio a)` is the left limit of the distribution function only when
`𝓝[<] a` is nontrivial.

The one-sided limits are proved for a first-countable topology with closed principal rays (for
instance a first-countable order topology) whose open sets are measurable. They need no assumption
on the variation of `ν`: countable additivity along monotone sequences is enough. That the values
on the intervals `(a, b]` and on the bottom element determine the measure is proved for a
second-countable order topology with its Borel σ-algebra.

## Main results

* `MeasureTheory.VectorMeasure.ext_of_Ioc`: on a second-countable order topology with its Borel
  σ-algebra, two vector measures which agree on all intervals `(a, b]` and on `botSet` are equal.
* `MeasureTheory.VectorMeasure.continuousWithinAt_Ioi_apply_Iic`: the distribution function is
  right-continuous.
* `MeasureTheory.VectorMeasure.tendsto_apply_Iic_nhdsLT`: it tends to `ν (Iio a)` along
  `𝓝[<] a`.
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
`BrownianMotion/FiniteVariation/VectorMeasure.lean` by Rémy Degenne, declarations `ext_of_Ioc`,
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
    refine Subset.antisymm (iUnion_subset fun n ↦ Iic_subset_Iio.2 (hu_lt n)) fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := (hu_lim.eventually_const_lt hx).exists
    exact mem_iUnion.2 ⟨n, hn.le⟩
  rw [← hU]
  exact tendsto_vectorMeasure_iUnion_atTop_nat hu.Iic fun _ ↦ measurableSet_Iic

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M] {ν : VectorMeasure α M}
  {a b : α}

/-- The increment of the distribution function of `ν` between `a ≤ b` is `ν (a, b]`. -/
theorem apply_Iic_sub_apply_Iic (hab : a ≤ b) : ν (Iic b) - ν (Iic a) = ν (Ioc a b) := by
  rw [← of_sdiff measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.2 hab), Iic_sdiff_Iic]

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
  have hI : ⋂ n, Iic (u n) = Iic a :=
    Subset.antisymm (fun x hx ↦ ge_of_tendsto' hu_lim fun n ↦ mem_iInter.1 hx n)
      (subset_iInter fun n ↦ Iic_subset_Iic.2 (hu_gt n).le)
  rw [← hI]
  exact tendsto_vectorMeasure_iInter_atTop_nat hu.Iic fun _ ↦ measurableSet_Iic

/-- The mass of `(x, a]` tends to the mass of `{a}` as `x` tends to `a` from the left. -/
theorem tendsto_apply_Ioc_nhdsLT (ν : VectorMeasure α M) (a : α) :
    Tendsto (fun x ↦ ν (Ioc x a)) (𝓝[<] a) (𝓝 (ν {a})) := by
  have h : ν {a} = ν (Iic a) - ν (Iio a) := by
    rw [← of_sdiff measurableSet_Iio measurableSet_Iic Iio_subset_Iic_self, Iic_sdiff_Iio_same]
  rw [h]
  refine (tendsto_const_nhds.sub (ν.tendsto_apply_Iic_nhdsLT a)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using apply_Iic_sub_apply_Iic (le_of_lt hx)

end Increments

/-- Two vector measures on a second-countable linear order which agree on all intervals `(a, b]`
and on the bottom element, if any, are equal. -/
theorem ext_of_Ioc [OrderTopology α] [SecondCountableTopology α] [BorelSpace α] {M : Type*}
    [AddCommGroup M] [TopologicalSpace M] [T2Space M] {μ ν : VectorMeasure α M}
    (h : ∀ a b, a ≤ b → μ (Ioc a b) = ν (Ioc a b)) (hbot : μ botSet = ν botSet) : μ = ν := by
  rcases isEmpty_or_nonempty α with hα | hα
  · ext s -
    simp [eq_empty_of_isEmpty s]
  obtain ⟨u, u_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop α
  obtain ⟨v, v_anti, hv⟩ := exists_seq_antitone_tendsto_atTop_atBot α
  -- an increasing union of intervals `(v n, w n]` is `s` without the bottom element
  have key {s : Set α} (hs : MeasurableSet s) (hs' : botSet ⊆ s) {w : ℕ → α} (hw : Monotone w)
      (hU : ⋃ n, Ioc (v n) (w n) = s \ botSet) : μ s = ν s := by
    have hm : Monotone fun n ↦ Ioc (v n) (w n) := v_anti.Ioc hw
    have hIoc (n : ℕ) : μ (Ioc (v n) (w n)) = ν (Ioc (v n) (w n)) := by
      rcases le_total (v n) (w n) with hn | hn
      · exact h _ _ hn
      · simp [Ioc_eq_empty_of_le hn]
    rw [← of_add_of_sdiff measurableSet_botSet hs hs',
      ← of_add_of_sdiff measurableSet_botSet hs hs', hbot, ← hU]
    congr 1
    refine tendsto_nhds_unique
      (tendsto_vectorMeasure_iUnion_atTop_nat hm fun n ↦ measurableSet_Ioc) ?_
    simp_rw [hIoc]
    exact tendsto_vectorMeasure_iUnion_atTop_nat hm fun n ↦ measurableSet_Ioc
  have hv' {x : α} (hx : x ∉ botSet) : ∀ᶠ n in atTop, v n < x := by
    obtain ⟨y, hy⟩ : ∃ y, y < x := by simpa [botSet, IsBot] using hx
    exact (hv.eventually_le_atBot y).mono fun n hn ↦ hn.trans_lt hy
  refine ext_of_Iic (fun a ↦ key measurableSet_Iic (fun x hx ↦ hx a) (w := fun _ ↦ a)
    monotone_const ?_) (key .univ (subset_univ _) u_mono ?_)
  · ext x
    simp only [mem_iUnion, mem_Ioc, Set.mem_sdiff, mem_Iic]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨hn.2, notMem_botSet_of_lt hn.1⟩,
      fun hx ↦ (hv' hx.2).exists.imp fun n hn ↦ ⟨hn, hx.1⟩⟩
  · ext x
    simp only [mem_iUnion, mem_Ioc, Set.mem_sdiff, mem_univ, true_and]
    exact ⟨fun ⟨n, hn⟩ ↦ notMem_botSet_of_lt hn.1,
      fun hx ↦ ((hv' hx).and (hu.eventually_ge_atTop x)).exists⟩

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
