/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Data.Set.Card

import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Lebesgue integrals of counting functions

For a countable family of null-measurable predicates `P k` on a measure space, the number of
indices `k` with `P k x` is a function of `x` with values in `ℕ∞`. Its Lebesgue integral is the
sum of the measures of the sets `{x | P k x}`, by exchanging the sum and the integral. For a
countable family of arbitrary sets, Markov's inequality bounds the outer measure of points in
more than `k` sets by the sum of their outer measures divided by `k + 1`.

## Main statements

* `MeasureTheory.lintegral_encard_setOf_eq_tsum₀`, `MeasureTheory.lintegral_encard_setOf_eq_tsum`
  and `MeasureTheory.lintegral_encard_setOf_le_tsum`: `∫⁻ x, #{k | P k x} ∂μ` equals
  `∑' k, μ {x | P k x}` for null-measurable (in particular measurable) predicates and is bounded
  above by that outer-measure sum in general.
* `MeasureTheory.lintegral_encard_sep_eq_setLIntegral_of_subset_iUnion`: an integral formula for the
  mean number of points of a random set in a measurable set `B` may be checked on the pieces of a
  countable measurable cover of `B`.
* `MeasureTheory.measure_lt_encard_setOf_le`: the outer measure of points in more than `k` sets
  of a countable family is at most the sum of their outer measures divided by `k + 1`.
* `MeasureTheory.measure_lt_card_filter_le`: the finite-family version using `Finset.filter`.
* `MeasureTheory.lintegral_enat_eq_tsum₀`, `MeasureTheory.lintegral_enat_eq_tsum` and
  `MeasureTheory.lintegral_enat_le_tsum`: `∫⁻ x, (f x : ℝ≥0∞) ∂μ` equals
  `∑' k, μ {x | (k : ℕ∞) < f x}` when strict superlevel sets are null-measurable (in particular
  measurable), and is bounded above by `∑' k, μ {x | (k : ℕ∞) < f x}` for arbitrary `f : β → ℕ∞`.
* `AEMeasurable.lintegral_sum_range_eq_tsum`: the weighted version for an `ℕ`-valued function `f`,
  `∫⁻ x, ∑ i < f x, g i ∂μ = ∑' i, g i * μ {x | i < f x}`.
* `AEMeasurable.lintegral_choose_two_eq_tsum`: the case `g i = i`, a tail-sum formula for the
  second binomial moment, `∫⁻ x, (f x).choose 2 ∂μ = ∑' i, i * μ {x | i < f x}`.
* `MeasureTheory.Measure.measure_Ioi_eq_tsum_singleton`: for a measure on `ℕ`, the tail
  `ν {k | j < k}` is the sum of the masses `ν {i + j + 1}`.
* `ENNReal.le_encard_setOf_natCast_lt`: an extended nonnegative number is at most the number of
  natural numbers below it.
* `MeasureTheory.lintegral_le_tsum_measure_natCast_lt`: for an arbitrary `f : β → ℝ≥0∞`,
  `∫⁻ x, f x ∂μ` is bounded above by `∑' m : ℕ, μ {x | (m : ℝ≥0∞) < f x}`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- The mean number of indices `k` with `P k x` is `∑' k, μ {x | P k x}`, for null-measurable
events `{x | P k x}`. -/
theorem lintegral_encard_setOf_eq_tsum₀ {ι β : Type*} [Countable ι] [MeasurableSpace β]
    (μ : Measure β) {P : ι → β → Prop} (hP : ∀ k, NullMeasurableSet {x | P k x} μ) :
    ∫⁻ x, ({k | P k x}.encard : ℝ≥0∞) ∂μ = ∑' k, μ {x | P k x} := by
  have hcount : ∀ x, ({k | P k x}.encard : ℝ≥0∞) = ∑' k, {x | P k x}.indicator (fun _ => 1) x :=
    fun x => by
    rw [← ENNReal.tsum_indicator_one]
    exact tsum_congr fun k => by simp only [Set.indicator, Set.mem_ofPred_eq]
  simp_rw [hcount]
  rw [lintegral_tsum fun k => aemeasurable_const.indicator₀ (hP k)]
  simp_rw [lintegral_indicator_const₀ (hP _), one_mul]

/-- The mean number of indices `k` with `P k x` is `∑' k, μ {x | P k x}`. -/
theorem lintegral_encard_setOf_eq_tsum {ι β : Type*} [Countable ι] [MeasurableSpace β]
    (μ : Measure β) {P : ι → β → Prop} (hP : ∀ k, MeasurableSet {x | P k x}) :
    ∫⁻ x, ({k | P k x}.encard : ℝ≥0∞) ∂μ = ∑' k, μ {x | P k x} :=
  lintegral_encard_setOf_eq_tsum₀ μ fun k => (hP k).nullMeasurableSet

/-- For an arbitrary countable family of (not necessarily measurable) predicates `P k`, the lower
Lebesgue integral of `#{k | P k x}` is bounded above by the sum of the outer measures
`μ {x | P k x}`. -/
theorem lintegral_encard_setOf_le_tsum {ι β : Type*} [Countable ι] [MeasurableSpace β]
    (μ : Measure β) (P : ι → β → Prop) :
    ∫⁻ x, ({k | P k x}.encard : ℝ≥0∞) ∂μ ≤ ∑' k, μ {x | P k x} := by
  let M : ι → Set β := fun k => toMeasurable μ {x | P k x}
  have hM : ∀ k, MeasurableSet {x | x ∈ M k} := fun k => measurableSet_toMeasurable μ _
  calc
    ∫⁻ x, ({k | P k x}.encard : ℝ≥0∞) ∂μ ≤ ∫⁻ x, ({k | x ∈ M k}.encard : ℝ≥0∞) ∂μ :=
      lintegral_mono fun x =>
        ENat.toENNReal_mono (Set.encard_le_encard fun k hk => subset_toMeasurable μ _ hk)
    _ = ∑' k, μ (M k) := lintegral_encard_setOf_eq_tsum μ hM
    _ = ∑' k, μ {x | P k x} := tsum_congr fun k => measure_toMeasurable _

/-- **Tail-sum formula for `ℕ∞`-valued functions.** The Lebesgue integral of an `ℕ∞`-valued
function whose strict superlevel sets are null-measurable is
`∑' k : ℕ, μ {x | (k : ℕ∞) < f x}`. -/
theorem lintegral_enat_eq_tsum₀ {β : Type*} [MeasurableSpace β] (μ : Measure β)
    {f : β → ℕ∞} (hf : ∀ k : ℕ, NullMeasurableSet {x | (k : ℕ∞) < f x} μ) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∑' k : ℕ, μ {x | (k : ℕ∞) < f x} :=
  (lintegral_congr fun _ => by simp).trans (lintegral_encard_setOf_eq_tsum₀ μ hf)

/-- **Tail-sum formula for `ℕ∞`-valued functions.** The Lebesgue integral of an `ℕ∞`-valued
function whose strict superlevel sets are measurable is `∑' k : ℕ, μ {x | (k : ℕ∞) < f x}`. -/
theorem lintegral_enat_eq_tsum {β : Type*} [MeasurableSpace β] (μ : Measure β)
    {f : β → ℕ∞} (hf : ∀ k : ℕ, MeasurableSet {x | (k : ℕ∞) < f x}) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∑' k : ℕ, μ {x | (k : ℕ∞) < f x} :=
  lintegral_enat_eq_tsum₀ μ fun k => (hf k).nullMeasurableSet

/-- **Outer-measure tail-sum bound for `ℕ∞`-valued functions.** For any (not necessarily
measurable) `f : β → ℕ∞`, the lower Lebesgue integral of `f` is bounded above by the sum of the
outer measures `μ {x | (k : ℕ∞) < f x}`. -/
theorem lintegral_enat_le_tsum {β : Type*} [MeasurableSpace β] (μ : Measure β) (f : β → ℕ∞) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≤ ∑' k : ℕ, μ {x | (k : ℕ∞) < f x} :=
  (lintegral_congr fun _ => by simp).trans_le
    (lintegral_encard_setOf_le_tsum μ fun (k : ℕ) x => (k : ℕ∞) < f x)

/-- **Weighted tail-sum formula.** For an almost everywhere measurable `ℕ`-valued function `f` and
weights `g i : ℝ≥0∞`, the integral of `∑ i < f x, g i` is the sum of the weights `g i` times the
measures of the sets `{x | i < f x}`. The weights `g i = 1` give the integral of `f` itself. -/
theorem _root_.AEMeasurable.lintegral_sum_range_eq_tsum {β : Type*} [MeasurableSpace β]
    {μ : Measure β} {f : β → ℕ} (hf : AEMeasurable f μ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ x, ∑ i ∈ Finset.range (f x), g i ∂μ = ∑' i, g i * μ {x | i < f x} := by
  have hm (i : ℕ) : NullMeasurableSet {x | i < f x} μ := nullMeasurableSet_lt aemeasurable_const hf
  have hsum (x : β) : ∑ i ∈ Finset.range (f x), g i =
      ∑' i, {x | i < f x}.indicator (fun _ ↦ g i) x := by
    rw [sum_eq_tsum_indicator]
    exact tsum_congr fun i ↦ by simp [Set.indicator_apply]
  simp only [hsum]
  rw [lintegral_tsum fun i ↦ aemeasurable_const.indicator₀ (hm i)]
  simp only [lintegral_indicator_const₀ (hm _)]

/-- **Tail-sum formula for the second binomial moment.** For an almost everywhere measurable
`ℕ`-valued function `f`, the integral of `f x * (f x - 1) / 2` is the sum over `i` of `i` times the
measure of the set `{x | i < f x}`. -/
theorem _root_.AEMeasurable.lintegral_choose_two_eq_tsum {β : Type*} [MeasurableSpace β]
    {μ : Measure β} {f : β → ℕ} (hf : AEMeasurable f μ) :
    ∫⁻ x, ((f x).choose 2 : ℝ≥0∞) ∂μ = ∑' i : ℕ, (i : ℝ≥0∞) * μ {x | i < f x} := by
  rw [← hf.lintegral_sum_range_eq_tsum]
  exact lintegral_congr fun x ↦ by rw [← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]

/-- The mass that a measure on `ℕ` gives to the integers above `j` is the sum of the masses of the
points `i + j + 1`. -/
theorem Measure.measure_Ioi_eq_tsum_singleton (ν : Measure ℕ) (j : ℕ) :
    ν (Set.Ioi j) = ∑' i : ℕ, ν {i + j + 1} := by
  have hIoi : Set.Ioi j = ⋃ i : ℕ, {i + j + 1} := by
    ext k
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨k - j - 1, by lia⟩, fun ⟨i, hi⟩ ↦ by lia⟩
  rw [hIoi, measure_iUnion (fun a b hab ↦ by simpa using hab) fun i ↦ measurableSet_singleton _]

/-- An extended nonnegative number `r` is at most the number of natural numbers below it. -/
theorem _root_.ENNReal.le_encard_setOf_natCast_lt (r : ℝ≥0∞) :
    r ≤ ({m : ℕ | (m : ℝ≥0∞) < r}.encard : ℝ≥0∞) := by
  -- The set is `{m | m < ⌈r⌉ₑ}`, whose cardinality is the extended ceiling `⌈r⌉ₑ ≥ r`.
  have hset : {m : ℕ | (m : ℝ≥0∞) < r} = {m : ℕ | (m : ℕ∞) < ⌈r⌉ₑ} := by
    ext
    simp [ENat.lt_ceil]
  rw [hset, Set.encard_setOf_natCast_lt]
  exact ENat.le_ceil_self

/-- **Outer-measure tail-sum bound for `ℝ≥0∞`-valued functions.** For any (not necessarily
measurable) `f : β → ℝ≥0∞`, the lower Lebesgue integral of `f` is bounded above by the sum of the
outer measures `μ {x | (m : ℝ≥0∞) < f x}` over the natural numbers `m`: `f x` is at most the
number of natural numbers below it. -/
theorem lintegral_le_tsum_measure_natCast_lt {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (f : β → ℝ≥0∞) : ∫⁻ x, f x ∂μ ≤ ∑' m : ℕ, μ {x | (m : ℝ≥0∞) < f x} :=
  (lintegral_mono fun x => ENNReal.le_encard_setOf_natCast_lt (f x)).trans
    (lintegral_encard_setOf_le_tsum μ fun (m : ℕ) x => (m : ℝ≥0∞) < f x)

/-- The outer measure of points lying in more than `k` sets of a countable family is at most
the sum of their outer measures divided by `k + 1`. The sets need not be measurable. -/
theorem measure_lt_encard_setOf_le {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (s : ι → Set Ω) (k : ℕ) :
    μ {ω | (k : ℕ∞) < {i | ω ∈ s i}.encard} ≤
      (∑' i, μ (s i)) / (k + 1 : ℝ≥0∞) := by
  let f (ω : Ω) : ℝ≥0∞ := {i | ω ∈ toMeasurable μ (s i)}.encard
  have hf : Measurable f := (Measurable.of_discrete (f := ENat.toENNReal)).comp <|
    measurable_encard.comp <| Measurable.of_mem fun i ↦
      (measurableSet_toMeasurable μ (s i)).mem
  have hfi : ∫⁻ ω, f ω ∂μ = ∑' i, μ (s i) := by
    simpa only [f, Set.ofPred_mem_eq, measure_toMeasurable] using
      lintegral_encard_setOf_eq_tsum μ
        (P := fun i ω ↦ ω ∈ toMeasurable μ (s i))
        (fun i ↦ measurableSet_toMeasurable μ (s i))
  have hsub : {ω | (k : ℕ∞) < {i | ω ∈ s i}.encard} ⊆
      {ω | (k + 1 : ℝ≥0∞) ≤ f ω} := by
    intro ω hω
    have hcount : {i | ω ∈ s i}.encard ≤ {i | ω ∈ toMeasurable μ (s i)}.encard :=
      Set.encard_mono fun i hi ↦ subset_toMeasurable μ (s i) hi
    have hge := ENat.natCast_add_one_le_iff.mpr (hω.trans_le hcount)
    simpa [f] using ENat.toENNReal_mono hge
  exact (measure_mono hsub).trans <|
    (meas_ge_le_lintegral_div hf.aemeasurable (by positivity) (by finiteness)).trans_eq
      (by rw [hfi])

/-- The outer measure of points lying in more than `k` sets of a finite family is at most
the sum of their outer measures divided by `k + 1`. The sets need not be measurable. -/
theorem measure_lt_card_filter_le {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (I : Finset ι) (s : ι → Set Ω) [∀ ω i, Decidable (ω ∈ s i)] (k : ℕ) :
    P {ω | k < (I.filter fun i ↦ ω ∈ s i).card} ≤
      (∑ i ∈ I, P (s i)) / (k + 1 : ℝ≥0∞) := by
  have hcount (ω : Ω) : {i : I | ω ∈ s i}.encard =
      ((I.filter fun i ↦ ω ∈ s i).card : ℕ∞) := by
    rw [← Subtype.val_injective.encard_image]
    have himage : Subtype.val '' {i : I | ω ∈ s i} = ↑(I.filter fun i ↦ ω ∈ s i) := by
      ext i
      simp [and_comm]
    rw [himage, Set.encard_coe_eq_coe_finsetCard]
  simpa only [hcount, ENat.natCast_lt_natCast, I.tsum_subtype (fun i ↦ P (s i))]
    using measure_lt_encard_setOf_le P (fun i : I ↦ s i) k

/-- **Localizing a mean count.** Let `{x | Z x ω}` be a random set and let the measurable set `B` be
covered by countably many measurable sets `W i`. If the mean number of its points in every
measurable subset of `B ∩ W i` is the integral of `f` over that subset, then the mean number of its
points in `B` is the integral of `f` over `B`. -/
theorem lintegral_encard_sep_eq_setLIntegral_of_subset_iUnion {X Ω ι : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] [Countable ι] {μ : Measure X} {P : Measure Ω} {Z : X → Ω → Prop}
    {f : X → ℝ≥0∞} {B : Set X} (hB : MeasurableSet B) {W : ι → Set X}
    (hW : ∀ i, MeasurableSet (W i)) (hBW : B ⊆ ⋃ i, W i)
    (hZ : ∀ C ⊆ B, MeasurableSet C → AEMeasurable (fun ω ↦ ({x ∈ C | Z x ω}.encard : ℝ≥0∞)) P)
    (h : ∀ i, ∀ C ⊆ B ∩ W i, MeasurableSet C →
      ∫⁻ ω, {x ∈ C | Z x ω}.encard ∂P = ∫⁻ x in C, f x ∂μ) :
    ∫⁻ ω, {x ∈ B | Z x ω}.encard ∂P = ∫⁻ x in B, f x ∂μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain rfl : B = ∅ := Set.subset_empty_iff.1 (by simpa using hBW)
    simp
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  -- cut `B` into disjoint pieces, each contained in one of the sets `W i`
  let D (n : ℕ) : Set X := B ∩ disjointed (W ∘ e) n
  have hDm (n : ℕ) : MeasurableSet (D n) := hB.inter (.disjointed (fun n ↦ hW (e n)) n)
  have hDd : Pairwise (Function.onFun Disjoint D) := fun i j hij ↦
    (disjoint_disjointed _ hij).mono Set.inter_subset_right Set.inter_subset_right
  have hDB : ⋃ n, D n = B := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_left]
    exact hBW.trans (he.iUnion_comp W).ge
  have hcount (ω : Ω) :
      ({x ∈ B | Z x ω}.encard : ℝ≥0∞) = ∑' n, ({x ∈ D n | Z x ω}.encard : ℝ≥0∞) := by
    have hU : {x ∈ B | Z x ω} = ⋃ n, {x ∈ D n | Z x ω} := by
      rw [← hDB]
      ext
      simp
    -- the number of points is the counting measure on the discrete σ-algebra
    let _ : MeasurableSpace X := ⊤
    simp only [← Measure.count_apply (MeasurableSpace.measurableSet_top), hU]
    exact measure_iUnion (fun i j hij ↦ (hDd hij).mono (Set.sep_subset _ _) (Set.sep_subset _ _))
      fun _ ↦ MeasurableSpace.measurableSet_top
  simp_rw [hcount]
  rw [lintegral_tsum fun n ↦ hZ _ Set.inter_subset_left (hDm n)]
  conv_rhs => rw [← hDB, lintegral_iUnion hDm hDd]
  exact tsum_congr fun n ↦
    h (e n) _ (Set.inter_subset_inter_right _ (disjointed_subset _ n)) (hDm n)

end MeasureTheory
