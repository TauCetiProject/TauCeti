/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.VectorMeasure.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Order.Cofinal
import TauCeti.MeasureTheory.Measure.BooleanPartition
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Order.Filter.AtTopBot.CompleteLattice

/-!
# Measurability and measure extensionality on ordered Borel spaces

Let `α` be a second-countable linear order with its order topology and Borel σ-algebra. A lower
semicontinuous function `f : δ → α` on a topological space `δ` whose open sets are measurable is
measurable (`LowerSemicontinuous.measurable`). If moreover the singletons of `δ` are measurable,
the same holds when lower semicontinuity fails at countably many points: the restriction of `f`
to the complement of these points is lower semicontinuous, hence measurable, and with measurable
singletons a function measurable off a countable set is measurable
(`measurable_of_measurable_on_compl_countable`).

Such functions arise, for instance, as the perimeter of the superlevel sets `{u > t}` of a
function `u` as a function of the level `t`, which is lower semicontinuous at every level whose
level set is null, hence off a countable set.

On a linearly ordered additive group with measurable negation, `|t| = max t (-t)` is measurable as
soon as the open sets are measurable (`TauCeti.measurable_abs_of_measurableNeg`), and the law of
`|X|` has null singletons when the law of `X` has
(`MeasureTheory.Measure.nullSingletonClass_map_abs`).

## Main results

* `TauCeti.measurableSet_Icc_of_closedIciTopology`: closed intervals are measurable in a preorder
  with closed principal upper and lower sets and measurable open sets.
* `TauCeti.measurable_of_countable_not_lowerSemicontinuousAt`: a function, on a space whose open
  sets and singletons are measurable, that is lower semicontinuous at all but countably many
  points is measurable.
* `TauCeti.measurable_iSup_of_isRightContinuous`: on a second-countable linear order, the
  supremum of an arbitrary family of right-continuous functions is measurable.
* `TauCeti.measurableSet_le_of_preorder` and `TauCeti.measurableSet_lt_of_preorder` give
  measurability of the sets where one measurable function is weakly or strictly below another
  in a second-countable preorder with measurable open sets and closed order graph.
* `TauCeti.aemeasurable_iSup_of_forall_biSup_le`: over a directed index whose filter `atTop` is
  countably generated, a supremum is almost everywhere measurable when its running suprema are.
* `TauCeti.measurable_abs_of_measurableNeg`: the absolute value is measurable on a linearly
  ordered additive group with measurable negation whose open sets are measurable.
* `MeasureTheory.Measure.nullSingletonClass_map_abs`: the law of `|X|` has null singletons when
  the law of `X` has.
* `MeasureTheory.Measure.ext_of_Iic'`: measures finite on initial intervals are determined by
  their masses on those intervals, without a finite-total-mass assumption.
* `MeasureTheory.Measure.ext_of_Iio_of_Ioi`: measures are determined by their masses on a point
  `c` and on the rays that stay away from `c`, when the rays have finite mass.
* `MeasureTheory.VectorMeasure.ext_of_Iic`: vector measures are determined by their values on the
  initial intervals and on the whole space.
* `MeasureTheory.VectorMeasure.ext_of_Ioc`: vector measures are determined by their values on the
  intervals `(a, b]` and on the bottom element, if any.

## Provenance

`MeasureTheory.VectorMeasure.ext_of_Ioc` is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/VectorMeasure.lean` by Rémy Degenne, declaration `ext_of_Ioc`. The
proof here is different.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace TauCeti

/-- Measurability of closed intervals needs only closed principal upper and lower sets,
even when the order relation need not be closed in the product. -/
theorem measurableSet_Icc_of_closedIciTopology {E : Type*} [Preorder E] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [ClosedIciTopology E] [ClosedIicTopology E]
    {a b : E} : MeasurableSet (Icc a b) := by
  rw [← Ici_inter_Iic]
  exact measurableSet_Ici.inter measurableSet_Iic

variable {α δ : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [LinearOrder α] [OrderTopology α] [SecondCountableTopology α]
  [TopologicalSpace δ] [MeasurableSpace δ] [OpensMeasurableSpace δ] [MeasurableSingletonClass δ]

/-- Let `δ` be a topological space whose open sets and singletons are measurable, and `α` a
second-countable linear order with its order topology and Borel σ-algebra. A function `f : δ → α`
that is lower semicontinuous at all but countably many points is measurable. -/
theorem measurable_of_countable_not_lowerSemicontinuousAt {f : δ → α}
    (hf : {x | ¬LowerSemicontinuousAt f x}.Countable) : Measurable f := by
  -- Off the countable exceptional set, `f` is lower semicontinuous, hence measurable.
  refine measurable_of_measurable_on_compl_countable _ hf
    (lowerSemicontinuous_restrict_iff.2 fun x hx => ?_).measurable
  exact (not_not.1 hx).lowerSemicontinuousWithinAt _

/-- On a second-countable linear order with its order topology and Borel σ-algebra, the pointwise
supremum of any family, countable or not, of right-continuous functions into a complete
second-countable linear order is measurable. -/
theorem measurable_iSup_of_isRightContinuous {ι β : Type*} [CompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β]
    [BorelSpace β] {f : ι → α → β} (hf : ∀ i, IsRightContinuous (f i)) :
    Measurable fun x ↦ ⨆ i, f i x :=
  measurable_of_Ioi fun c ↦ MeasurableSet.of_mem_nhdsGT fun x hx ↦ by
    obtain ⟨i, hi⟩ := lt_iSup_iff.1 (mem_preimage.1 hx)
    exact Filter.mem_of_superset ((hf i x).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hi))
      fun y hy ↦ hy.trans_le (le_iSup (fun i ↦ f i y) i)

/-- Let the index `ι` be a directed order whose filter `atTop` is countably generated. The supremum
of a family of functions indexed by `ι`, with values in a complete second-countable linear order, is
almost everywhere measurable as soon as its running suprema `⨆ t ≤ T, f t` are. The index need not
be countable. -/
theorem aemeasurable_iSup_of_forall_biSup_le {ι Ω β : Type*} [Preorder ι] [IsDirectedOrder ι]
    [(Filter.atTop : Filter ι).IsCountablyGenerated] [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {f : ι → Ω → β}
    (hf : ∀ T, AEMeasurable (fun ω ↦ ⨆ t ≤ T, f t ω) μ) :
    AEMeasurable (fun ω ↦ ⨆ t, f t ω) μ := by
  cases isEmpty_or_nonempty ι
  · simp
  obtain ⟨u, -, -, h⟩ := exists_seq_iSup_eq_iSup_biSup_le f
  replace h : (fun ω ↦ ⨆ t, f t ω) = fun ω ↦ ⨆ n, ⨆ t ≤ u n, f t ω := by
    simpa only [funext_iff, iSup_apply] using h
  rw [h]
  exact AEMeasurable.iSup fun n ↦ hf (u n)

/-- The absolute value on a linearly ordered additive group with measurable negation and an
order-closed, second-countable topology whose open sets are measurable is measurable. Unlike
`measurable_abs`, this does not need `MeasurableSup₂`, which is available for a Borel σ-algebra
but not for one that only contains the open sets. -/
theorem measurable_abs_of_measurableNeg {β : Type*} [AddGroup β] [LinearOrder β]
    [TopologicalSpace β] [OrderClosedTopology β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] [MeasurableNeg β] : Measurable fun t : β ↦ |t| := by
  simpa only [abs_eq_max_neg] using measurable_id'.max measurable_neg

section Preorder

variable {X Y : Type*} [MeasurableSpace X] [Preorder Y] [TopologicalSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] [SecondCountableTopology Y] [OrderClosedTopology Y] {f g : X → Y}

/-- The set where `f x ≤ g x` is measurable for measurable maps into a second-countable
preorder with measurable open sets and closed order graph. This extends `measurableSet_le`
beyond partial orders. -/
theorem measurableSet_le_of_preorder (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x ≤ g x} :=
  -- The comparison set is the preimage of the order graph under x ↦ (f x, g x).
  OrderClosedTopology.isClosed_le'.measurableSet.preimage (hf.prodMk hg)

/-- The set where `f x < g x` is measurable for measurable maps into a second-countable
preorder with measurable open sets and closed order graph. This extends `measurableSet_lt`
beyond linear orders. -/
theorem measurableSet_lt_of_preorder (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x < g x} := by
  simpa only [lt_iff_le_not_ge, Set.ofPred_and, Set.compl_ofPred] using
    (measurableSet_le_of_preorder hf hg).inter (measurableSet_le_of_preorder hg hf).compl

end Preorder

/-- The Boolean vector recording which coordinates are positive is measurable. -/
theorem measurable_pi_decide_pos {α ι : Type*} [Preorder α] [DecidableLT α] [Zero α]
    [TopologicalSpace α] [OrderClosedTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] :
    Measurable fun (x : ι → α) i ↦ decide (0 < x i) := by
  convert measurable_pi_decide_mem (A := fun i ↦ {x : ι → α | 0 < x i}) fun i ↦ ?_
  convert ((measurableSet_Ici (a := (0 : α))).diff (measurableSet_Iic (a := 0))).preimage
    (measurable_pi_apply i : Measurable fun x : ι → α ↦ x i) using 1
  ext x
  simp [lt_iff_le_not_ge]

end TauCeti

namespace MeasureTheory.Measure

/-- The law of `|X|` has null singletons when the law of `X` has: the fibre of `t` under `|·|` is
contained in `{t, -t}`. -/
theorem nullSingletonClass_map_abs {β : Type*} [AddGroup β] [LinearOrder β] [TopologicalSpace β]
    [OrderClosedTopology β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] [MeasurableNeg β] (μ : Measure β) [NullSingletonClass μ] :
    NullSingletonClass (μ.map fun t ↦ |t|) :=
  nullSingletonClass_map_of_countable_preimage
    TauCeti.measurable_abs_of_measurableNeg.aemeasurable fun t ↦
      ((toFinite {t, -t}).subset fun _ hs ↦ eq_or_eq_neg_of_abs_eq hs).countable

/-- Two measures finite on initial intervals are equal if they agree on all initial intervals.
Unlike `Measure.ext_of_Iic`, this does not require finite total mass. -/
theorem ext_of_Iic' {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [SecondCountableTopology α] [LinearOrder α] [OrderTopology α] [BorelSpace α]
    (μ ν : Measure α) (hμ : ∀ a, μ (Iic a) ≠ ∞)
    (h : ∀ a, μ (Iic a) = ν (Iic a)) : μ = ν := by
  -- This follows Mathlib's `Measure.ext_of_Ico'`: the intervals `Iic a` with `a` in a countable
  -- dense set `s` form a countable cover of `α` by sets of finite mass, so
  -- `Measure.ext_of_generateFrom_of_cover_subset` applies.
  obtain ⟨s, hs, hd, -, htop⟩ := exists_countable_dense_bot_top α
  -- `IsCofinal s` unfolds to `∀ x, ∃ y ∈ s, x ≤ y`, which `Dense.exists_ge'` provides.
  have hcof : IsCofinal s := fun x => hd.exists_ge' htop x
  exact ext_of_generateFrom_of_cover_subset (T := Iic '' s)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic α)) isPiSystem_Iic
    (image_subset_range _ _) (hs.image _)
    ((sUnion_image _ _).trans (isCofinal_iff_iUnion_Iic_eq_univ.1 hcof))
    (forall_mem_image.2 fun a _ => hμ a) (forall_mem_range.2 h)

section Rays

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [SecondCountableTopology α]
  [LinearOrder α] [OrderTopology α] [BorelSpace α] [DenselyOrdered α] {μ ν : Measure α}

/-- Two measures that agree on the rays `(x, ∞)` with `x > c`, with finite masses there, agree on
`(c, ∞)`, even when the mass of `(c, ∞)` is infinite. -/
theorem restrict_Ioi_eq_of_forall_Ioi {c : α}
    (hμ : ∀ x, c < x → μ (Ioi x) ≠ ∞) (h : ∀ x, c < x → μ (Ioi x) = ν (Ioi x)) :
    μ.restrict (Ioi c) = ν.restrict (Ioi c) := by
  have hfin (x : α) (hx : c < x) : μ.restrict (Ioi x) = ν.restrict (Ioi x) := by
    have := isFiniteMeasure_restrict.2 (hμ x hx)
    have := isFiniteMeasure_restrict.2 (h x hx ▸ hμ x hx)
    refine ext_of_Iic _ _ fun a ↦ ?_
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _)]
    simp only [restrict_apply_univ, restrict_apply measurableSet_Ioi, Ioi_inter_Ioi,
      h x hx, h _ (hx.trans_le (le_max_right a x))]
  rcases (Ioi c).eq_empty_or_nonempty with hc | ⟨b, hb⟩
  · simp [hc]
  obtain ⟨u, hanti, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hb
  rw [← (isGLB_of_tendsto_atTop hanti.antitone hlim).iUnion_Ioi_eq, restrict_iUnion_congr]
  exact fun n ↦ hfin _ (hu n).1

/-- Two measures that agree on the rays `(-∞, x)` with `x < c`, with finite masses there, agree on
`(-∞, c)`, even when the mass of `(-∞, c)` is infinite. -/
theorem restrict_Iio_eq_of_forall_Iio {c : α}
    (hμ : ∀ x, x < c → μ (Iio x) ≠ ∞) (h : ∀ x, x < c → μ (Iio x) = ν (Iio x)) :
    μ.restrict (Iio c) = ν.restrict (Iio c) :=
  restrict_Ioi_eq_of_forall_Ioi (α := αᵒᵈ) hμ h

/-- **Extensionality away from a point.** Two measures are equal if they give the same mass to
`{c}` and to every ray `(-∞, x)` with `x < c` and `(x, ∞)` with `c < x`, the masses of the rays
being finite. The measures may be infinite near `c`, as Lévy measures are near `0`. -/
theorem ext_of_Iio_of_Ioi (c : α)
    (hc : μ {c} = ν {c}) (hμ_Iio : ∀ x, x < c → μ (Iio x) ≠ ∞)
    (hμ_Ioi : ∀ x, c < x → μ (Ioi x) ≠ ∞) (hIio : ∀ x, x < c → μ (Iio x) = ν (Iio x))
    (hIoi : ∀ x, c < x → μ (Ioi x) = ν (Ioi x)) : μ = ν := by
  have h : (univ : Set α) = {c} ∪ (Iio c ∪ Ioi c) := by
    rw [Iio_union_Ioi, union_compl_self]
  rw [← restrict_univ (μ := μ), ← restrict_univ (μ := ν), h, restrict_union_congr,
    restrict_union_congr, restrict_singleton, restrict_singleton, hc]
  exact ⟨rfl, restrict_Iio_eq_of_forall_Iio hμ_Iio hIio, restrict_Ioi_eq_of_forall_Ioi hμ_Ioi hIoi⟩

end Rays

end MeasureTheory.Measure

namespace MeasureTheory.VectorMeasure

/-- Two vector measures on a second-countable linear order are equal if they agree on all initial
intervals and on the whole space. -/
theorem ext_of_Iic {α M : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [SecondCountableTopology α] [LinearOrder α] [OrderTopology α] [BorelSpace α]
    [AddCommGroup M] [TopologicalSpace M] [T2Space M] {μ ν : VectorMeasure α M}
    (h : ∀ a, μ (Iic a) = ν (Iic a)) (huniv : μ univ = ν univ) : μ = ν :=
  ext_of_generateFrom (range Iic) (forall_mem_range.2 h)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic α)) isPiSystem_Iic huniv

/-- Two vector measures on a second-countable linear order which agree on all intervals `(a, b]`
and on the bottom element, if any, are equal. -/
theorem ext_of_Ioc {α M : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [SecondCountableTopology α] [LinearOrder α] [OrderTopology α] [BorelSpace α]
    [AddCommGroup M] [TopologicalSpace M] [T2Space M] {μ ν : VectorMeasure α M}
    (h : ∀ a b, a ≤ b → μ (Ioc a b) = ν (Ioc a b)) (hbot : μ botSet = ν botSet) : μ = ν := by
  refine ext_of_generateFrom _ ?_ (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc α))
    (isPiSystem_Ioc id id) ?_
  · rintro _ ⟨a, b, hab, rfl⟩
    exact h a b hab.le
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [univ_eq_empty_iff.2 hα]
  -- the complement of the bottom element is the increasing union of intervals `(v n, u n]`
  obtain ⟨u, u_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop α
  obtain ⟨v, v_anti, hv⟩ := exists_seq_antitone_tendsto_atTop_atBot α
  have hU : ⋃ n, Ioc (v n) (u n) = univ \ botSet := by
    ext x
    simp only [mem_iUnion, mem_Ioc, Set.mem_sdiff, mem_univ, true_and]
    refine ⟨fun ⟨n, hn⟩ ↦ notMem_botSet_of_lt hn.1, fun hx ↦ ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, y < x := by simpa [botSet, IsBot] using hx
    exact ((hv.eventually_le_atBot y).and (hu.eventually_ge_atTop x)).exists.imp
      fun n hn ↦ ⟨hn.1.trans_lt hy, hn.2⟩
  have hm : Monotone fun n ↦ Ioc (v n) (u n) := v_anti.Ioc u_mono
  have hIoc (n : ℕ) : μ (Ioc (v n) (u n)) = ν (Ioc (v n) (u n)) := by
    rcases le_total (v n) (u n) with hn | hn
    · exact h _ _ hn
    · simp [Ioc_eq_empty_of_le hn]
  rw [← of_add_of_sdiff measurableSet_botSet .univ (subset_univ _),
    ← of_add_of_sdiff measurableSet_botSet .univ (subset_univ _), hbot, ← hU]
  congr 1
  refine tendsto_nhds_unique
    (tendsto_vectorMeasure_iUnion_atTop_nat hm fun n ↦ measurableSet_Ioc) ?_
  simp_rw [hIoc]
  exact tendsto_vectorMeasure_iUnion_atTop_nat hm fun n ↦ measurableSet_Ioc

end MeasureTheory.VectorMeasure
