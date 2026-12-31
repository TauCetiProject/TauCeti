/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.Data.Set.BoolIndicator
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRight

/-!
# Continuity of measures

For a measure `μ` and a function `f` into a linear order `β` with the order topology, the map
`s ↦ μ {y | s < f y}` is the distribution function of `f`. We assume that `β` is first countable
and show that this map is right continuous at every point `t`, with no measurability, finiteness
or integrability hypothesis on `μ` or `f`.

The point `t` is right isolated if the right neighbourhood filter `𝓝[>] t` is trivial, which
happens when `t` is maximal or has an immediate successor; right continuity is then automatic.
Otherwise `t` is a right accumulation point, and right continuity is continuity from below of `μ`
along the sets `{s < f}` for `s ↓ t`, which increase to `{t < f}`. In a densely ordered `β`, a
point `t` with `c < μ {y | t < f y}` is not maximal, hence is a right accumulation point, which
gives a strictly higher level `s > t` with `c < μ {y | s < f y}`. Dually, continuity from above
shows that the part of a set of finite measure where `t < f y < r` has measure tending to `0` as
`r ↓ t`, for null measurable sublevel sets.

For a finite measure, the Boolean indicators of finite partial unions converge to the indicator
of the countable union in measure. More generally, for an increasing family of measurable sets
whose union has finite measure, the measure of the symmetric difference of each set with the union
tends to zero. By continuity from below, if almost every point lies in `G n` for all large `n`,
then most of any set `Y`, in measure, lies in `G n` for all `n` beyond some `N`, and the measure of
`G n` tends to the total mass. Similarly, if
almost every path of a family `f t` is bounded above, the set where the whole path lies below `n`
has measure tending to the total mass. Finally, a bound on the measure of an event which increases
with a countable set of indices, and which is the union of its values on the finite subsets, follows
from the same bound for these finite subsets. Continuity from below also holds along a countably
generated filter: the measure of the complement of the intersection of its members is the supremum
of the measures of their complements.

By continuity from above, if countably many sets cover a set `A` of finite measure up to a set of
measure less than `ε`, then so do finitely many of them. The sets only need to be null measurable
for the restriction of the measure to `A`, and `A` need not be measurable.

In a densely ordered target, a uniform bound on the distribution function over a set of levels
also holds at its greatest lower bound, by `exists_lt_lt_measure_setOf_lt`.

## Main statements

* `MeasureTheory.Measure.continuousWithinAt_Ici_measure_setOf_lt`: right continuity of
  `s ↦ μ {y | s < f y}`.
* `MeasureTheory.Measure.exists_lt_lt_measure_setOf_lt`: if `c < μ {y | t < f y}`, then
  `c < μ {y | s < f y}` for some `s > t`, when the order is dense.
* `MeasureTheory.Measure.measure_setOf_lt_le_of_isGLB`: a bound on `μ {y | s < f y}` for all
  `s ∈ S` holds at the greatest lower bound of `S` when the order is dense.
* `MeasureTheory.Measure.tendsto_measure_inter_setOf_lt_nhdsGT`: if `t < f` on a set `s` of
  finite measure, the measure of `s ∩ {y | f y < r}` tends to `0` as `r` decreases to `t`, when
  these sets are null measurable.
* `MeasureTheory.exists_finset_measure_sdiff_biUnion_lt`: if countably many sets cover a set of
  finite measure up to measure less than `ε`, then so do finitely many of them.
* `TauCeti.tendsto_measure_symmDiff_iUnion_of_monotone`: the sets of an increasing family whose
  union has finite measure converge in measure to the union.
* `TauCeti.exists_lt_measure_inter_setOf_forall_ge`: if almost every point is eventually in `G n`,
  then the points of `Y` lying in `G n` for all `n ≥ N` have measure close to `μ Y` for large `N`.
* `TauCeti.measure_le_of_eventually_mem_of_frequently_measure_le`: a set whose points lie in
  eventually every `G i` has measure at most every bound that the measures of the `G i` satisfy
  frequently.
* `TauCeti.le_measure_setOf_frequently_mem`: for a finite measure, if frequently many `G i` have
  measure at least `δ`, then so has the set of points which lie in frequently many `G i`.
* `TauCeti.tendsto_measure_of_ae_eventually_mem`: if almost every point is eventually in `G i`,
  along a countably generated filter, then `μ (G i)` tends to `μ univ`.
* `TauCeti.mul_measure_le_of_forall_finset`: a bound on the measure of an event depending
  monotonically on a countable set of indices follows from the same bound for its finite subsets.
* `TauCeti.mul_measure_exists_mem_le_of_forall_finset`: the same for the event that one of
  countably many conditions holds.
* `TauCeti.tendsto_measure_setOf_forall_le_natCast`: if almost every path `t ↦ f t x` is bounded
  above, the measure of `{x | ∀ t, f t x ≤ n}` tends to `μ univ` as `n → ∞`.
* `TauCeti.measure_compl_ker`: `μ l.kerᶜ = ⨆ s ∈ l, μ sᶜ` for a countably generated filter `l`.
-/

@[expose] public section

open Set Filter Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
  [FirstCountableTopology β] (μ : Measure α) {f : α → β} {t : β}

/-- **Right continuity of the distribution function.** For every `t`, the map
`s ↦ μ {y | s < f y}` is continuous within `Ici t` at `t`, for an arbitrary measure `μ` and an
arbitrary function `f`, in a first countable linear order with the order topology. -/
theorem continuousWithinAt_Ici_measure_setOf_lt :
    ContinuousWithinAt (fun s ↦ μ {y | s < f y}) (Ici t) t := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  by_cases ht : Order.IsPredPrelimit t
  · have : (atBot : Filter (Ioi t)).IsCountablyGenerated := by
      rw [← comap_coe_Ioi_nhdsGT t ht]
      infer_instance
    have hunion : {y | t < f y} = ⋃ s : Ioi t, {y | (s : β) < f y} := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, mem_Ioi, exists_prop]
      refine ⟨fun hy ↦ ?_, fun ⟨s, hts, hsy⟩ ↦ hts.trans hsy⟩
      obtain ⟨s, hts, hsy⟩ := (not_covBy_iff hy).1 (ht _)
      exact ⟨s, hts, hsy⟩
    have hanti : Antitone fun s : Ioi t ↦ {y | (s : β) < f y} :=
      fun a b hab y hy ↦ (Subtype.coe_le_coe.2 hab).trans_lt hy
    rw [ContinuousWithinAt, ← map_coe_Ioi_atBot t ht, tendsto_map'_iff, hunion]
    exact tendsto_measure_iUnion_atBot hanti
  · obtain ⟨b, hb⟩ := Order.not_isPredPrelimit_iff.1 ht
    simp [ContinuousWithinAt, hb.nhdsGT]

/-- In a densely ordered first countable linear order with the order topology, if
`c < μ {y | t < f y}`, then `c < μ {y | s < f y}` for some `s > t`. No measurability or finiteness
hypothesis on `μ` or `f` is needed. -/
theorem exists_lt_lt_measure_setOf_lt [DenselyOrdered β] {c : ℝ≥0∞} (h : c < μ {y | t < f y}) :
    ∃ s, t < s ∧ c < μ {y | s < f y} := by
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (zero_le.trans_lt h).ne'
  have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨f y, hy⟩
  have hc := (continuousWithinAt_Ioi_iff_Ici.2 (continuousWithinAt_Ici_measure_setOf_lt μ (f := f)
    (t := t))).tendsto.eventually_const_lt h
  exact (hc.and self_mem_nhdsWithin).exists.imp fun s hs ↦ ⟨hs.2, hs.1⟩

/-- In a densely ordered target, if the strict superlevel sets at all levels in `S` have outer
measure at most `δ`, so does the strict superlevel set at the greatest lower bound of `S`. -/
theorem measure_setOf_lt_le_of_isGLB [DenselyOrdered β] {S : Set β} {δ : ℝ≥0∞}
    (hS : ∀ s ∈ S, μ {y | s < f y} ≤ δ) (ht : IsGLB S t) :
    μ {y | t < f y} ≤ δ := by
  by_contra! h
  obtain ⟨u, htu, hu⟩ := μ.exists_lt_lt_measure_setOf_lt h
  obtain ⟨s, hs, -, hsu⟩ := ht.exists_between htu
  exact hu.not_ge ((measure_mono fun y hy ↦ hsu.trans hy).trans (hS s hs))

/-- **Continuity from above at a strict lower bound.** If `t < f` on a set `s` of finite measure
and the sets `s ∩ {y | f y < r}`, `r > t`, are null measurable, then their measure tends to `0` as
`r` decreases to `t`. -/
theorem tendsto_measure_inter_setOf_lt_nhdsGT {s : Set α}
    (hm : ∀ r > t, NullMeasurableSet (s ∩ {y | f y < r}) μ) (hs : μ s ≠ ∞)
    (hpos : ∀ y ∈ s, t < f y) :
    Tendsto (fun r ↦ μ (s ∩ {y | f y < r})) (𝓝[>] t) (𝓝 0) := by
  rcases (Ioi t).eq_empty_or_nonempty with h | ⟨r, hr⟩
  · rw [h, nhdsWithin_empty]
    exact tendsto_bot
  have hempty : ⋂ r > t, s ∩ {y | f y < r} = ∅ := eq_empty_of_forall_notMem fun y hy ↦
    lt_irrefl (f y) (mem_iInter₂.1 hy (f y) (hpos y (mem_iInter₂.1 hy r hr).1)).2
  simpa [hempty, Function.comp_def] using tendsto_measure_biInter_gt hm
    (fun i j _ hij ↦ inter_subset_inter_right _ fun y hy ↦ lt_of_lt_of_le hy hij)
    ⟨r, hr, ((measure_mono inter_subset_left).trans_lt hs.lt_top).ne⟩

section BoolIndicator

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The real measure of disagreement between the indicators of a countable union and its
finite partial unions tends to zero. -/
theorem tendsto_measureReal_ne_boolIndicator (s : ℕ → Set X)
    [IsFiniteMeasure μ] (hs : ∀ n, MeasurableSet (s n)) :
    Tendsto (fun n ↦ μ.real {x | (⋃ i, s i).boolIndicator x ≠ (accumulate s n).boolIndicator x})
      atTop (𝓝 0) := by
  have hset (n : ℕ) :
      {x | (⋃ i, s i).boolIndicator x ≠ (accumulate s n).boolIndicator x} =
        (⋃ i, s i) \ accumulate s n := by
    classical
    ext x
    have hsub : accumulate s n ⊆ ⋃ i, s i := by
      rw [← iUnion_accumulate]
      exact subset_iUnion _ n
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    by_cases ha : x ∈ accumulate s n
    · simp [Set.boolIndicator, ha, hsub ha]
    · by_cases hu : x ∈ ⋃ i, s i <;> simp [Set.boolIndicator, ha, hu]
  have hmeas (n : ℕ) : MeasurableSet (accumulate s n) := by
    rw [accumulate_def]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hs i
  have hsub (n : ℕ) : accumulate s n ⊆ ⋃ i, s i := by
    rw [← iUnion_accumulate]
    exact subset_iUnion _ n
  have hprob : Tendsto (fun n ↦ μ {x | (⋃ i, s i).boolIndicator x ≠
      (accumulate s n).boolIndicator x}) atTop (𝓝 0) := by
    simp_rw [hset, measure_sdiff (hsub _) (hmeas _).nullMeasurableSet (measure_ne_top _ _)]
    exact (ENNReal.tendsto_const_sub_nhds_zero_iff (measure_ne_top μ _)
      (fun n ↦ measure_mono (hsub n))).2 tendsto_measure_iUnion_accumulate
  simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hprob

end BoolIndicator

end MeasureTheory.Measure

namespace MeasureTheory

/-- If countably many sets `f i`, `i ∈ s`, cover a set `A` of finite measure up to a set of measure
less than `ε`, then so do finitely many of them. The sets `f i` only need to be null measurable for
the restriction of `μ` to `A`; neither disjointness of the family nor measurability of `A` is
needed. -/
theorem exists_finset_measure_sdiff_biUnion_lt {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ι → Set α} {s : Set ι} {A : Set α} {ε : ℝ≥0∞} (hs : s.Countable)
    (hf : ∀ i ∈ s, NullMeasurableSet (f i) (μ.restrict A)) (hA : μ A ≠ ∞)
    (h : μ (A \ ⋃ i ∈ s, f i) < ε) :
    ∃ F : Finset ι, ↑F ⊆ s ∧ μ (A \ ⋃ i ∈ F, f i) < ε := by
  have := hs.to_subtype
  have hrestrict {B : Set α} (hB : NullMeasurableSet B (μ.restrict A)) :
      μ.restrict A Bᶜ = μ (A \ B) := by
    rw [Measure.restrict_apply₀ hB.compl, inter_comm, Set.sdiff_eq]
  have hmeas (F : Finset s) : NullMeasurableSet (⋃ i ∈ F, f i) (μ.restrict A) :=
    F.nullMeasurableSet_biUnion fun i _ ↦ hf i i.property
  have hunion : ⋃ F : Finset s, ⋃ i ∈ F, f i = ⋃ i ∈ s, f i := by
    rw [← iUnion_eq_iUnion_finset, biUnion_eq_iUnion]
  -- Continuity from above of `μ.restrict A` along the complements of the finite unions.
  have hlim := tendsto_measure_iInter_atTop (μ := μ.restrict A)
    (s := fun F : Finset s ↦ (⋃ i ∈ F, f i)ᶜ) (fun F ↦ (hmeas F).compl)
    (fun F G hFG ↦ compl_subset_compl.2 (biUnion_subset_biUnion_left hFG))
    ⟨∅, by rw [hrestrict (hmeas ∅)]; exact measure_ne_top_of_subset sdiff_subset hA⟩
  rw [← compl_iUnion, hunion, hrestrict (B := ⋃ i ∈ s, f i) (.biUnion hs hf)] at hlim
  obtain ⟨F, hF⟩ := (hlim.eventually_lt_const h).exists
  rw [Function.comp_apply, hrestrict (hmeas F)] at hF
  exact ⟨F.map (Function.Embedding.subtype (· ∈ s)), by simp, by simpa using hF⟩

end MeasureTheory

namespace TauCeti

open MeasureTheory
open scoped symmDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For an increasing family of measurable sets whose union has finite measure, the measure of
the symmetric difference of each set with the union tends to zero. -/
theorem tendsto_measure_symmDiff_iUnion_of_monotone {ι : Type*} [Preorder ι]
    [IsCountablyGenerated (atTop : Filter ι)] {t : ι → Set X} (ht : ∀ i, MeasurableSet (t i))
    (hmono : Monotone t) (hμ : μ (⋃ i, t i) ≠ ∞) :
    Tendsto (fun i ↦ μ (t i ∆ ⋃ j, t j)) atTop (𝓝 0) := by
  have hdiff (i : ι) : μ (t i ∆ ⋃ j, t j) = μ (⋃ j, t j) - μ (t i) := by
    rw [symmDiff_of_le (Set.subset_iUnion t i),
      measure_sdiff (Set.subset_iUnion t i) (ht i).nullMeasurableSet
        (ne_top_of_le_ne_top hμ (measure_mono (Set.subset_iUnion t i)))]
  simp_rw [hdiff]
  have := ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_measure_iUnion_atTop (μ := μ) hmono)
    (.inl hμ)
  rwa [tsub_self] at this

/-- If almost every point lies in `G n` for all large `n`, then for every `r < μ Y` there is an `N`
such that more than `r` of `Y`, in measure, consists of points lying in `G n` for every `n ≥ N`. -/
theorem exists_lt_measure_inter_setOf_forall_ge {G : ℕ → Set X}
    (hev : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n) {Y : Set X} {r : ℝ≥0∞} (hr : r < μ Y) :
    ∃ N, r < μ (Y ∩ {x | ∀ n ≥ N, x ∈ G n}) := by
  have hmono : Monotone fun N ↦ Y ∩ {x | ∀ n ≥ N, x ∈ G n} :=
    fun N N' hNN' x hx ↦ ⟨hx.1, fun n hn ↦ hx.2 n (hNN'.trans hn)⟩
  have hYF : μ Y ≤ μ (⋃ N, Y ∩ {x | ∀ n ≥ N, x ∈ G n}) := by
    refine measure_mono_ae ?_
    filter_upwards [hev] with x hx hxY
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx
    exact mem_iUnion.2 ⟨N, hxY, hN⟩
  exact ((tendsto_order.1 (tendsto_measure_iUnion_atTop hmono)).1 _ (hr.trans_le hYF)).exists

/-- If almost every point of `s` lies in `G i` for eventually every `i`, and `G i` has measure at
most `c` for frequently many `i`, then `s` has measure at most `c`. No measurability is needed. -/
theorem measure_le_of_eventually_mem_of_frequently_measure_le {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → Set X} {s : Set X} {c : ℝ≥0∞}
    (hev : ∀ᵐ x ∂μ, x ∈ s → ∀ᶠ i in l, x ∈ G i) (hc : ∃ᶠ i in l, μ (G i) ≤ c) : μ s ≤ c := by
  obtain ⟨u, hu, huc⟩ := exists_seq_forall_of_frequently hc
  by_contra! hlt
  have hev' : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G (u n) ∪ sᶜ := by
    filter_upwards [hev] with x hx
    by_cases hxs : x ∈ s
    · exact (hu.eventually (hx hxs)).mono fun n hn ↦ .inl hn
    · exact .of_forall fun n ↦ .inr hxs
  obtain ⟨N, hN⟩ := exists_lt_measure_inter_setOf_forall_ge hev' hlt
  refine (hN.trans_le (measure_mono fun x hx ↦ ?_)).not_ge (huc N)
  exact (hx.2 N le_rfl).resolve_right (notMem_compl_iff.2 hx.1)

/-- For a finite measure and null measurable sets `G i`, if `G i` has measure at least `δ` for
frequently many `i`, along a countably generated filter, then the set of points which lie in `G i`
for frequently many `i` has measure at least `δ`. -/
theorem le_measure_setOf_frequently_mem [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → Set X} (hG : ∀ i, NullMeasurableSet (G i) μ) {δ : ℝ≥0∞}
    (h : ∃ᶠ i in l, δ ≤ μ (G i)) : δ ≤ μ {x | ∃ᶠ i in l, x ∈ G i} := by
  obtain ⟨i, hi⟩ := h.exists
  have hδ : δ ≤ μ univ := hi.trans (measure_mono (subset_univ _))
  have hcompl : μ {x | ∃ᶠ i in l, x ∈ G i}ᶜ ≤ μ univ - δ :=
    measure_le_of_eventually_mem_of_frequently_measure_le (G := fun i ↦ (G i)ᶜ)
      (.of_forall fun x hx ↦ not_frequently.1 hx) (h.mono fun i hi ↦ by
        rw [measure_compl₀ (hG i) (measure_ne_top _ _)]
        exact tsub_le_tsub_left hi _)
  have hadd : δ + (μ univ - δ) ≤ μ {x | ∃ᶠ i in l, x ∈ G i} + (μ univ - δ) := by
    rw [add_tsub_cancel_of_le hδ]
    exact (measure_univ_le_add_compl _).trans (by gcongr)
  exact (ENNReal.add_le_add_iff_right (by finiteness)).1 hadd

/-- If almost every point lies in `G i` eventually along a countably generated filter, then the
measure of `G i` tends to the total mass `μ univ`. The sets `G i` need not be measurable, nor `μ`
finite. -/
theorem tendsto_measure_of_ae_eventually_mem {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {G : ι → Set X} (hev : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ G i) :
    Tendsto (fun i ↦ μ (G i)) l (𝓝 (μ univ)) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦
    .of_forall fun n ↦ (measure_mono (subset_univ _)).trans_lt hr⟩
  obtain ⟨N, hN⟩ :=
    exists_lt_measure_inter_setOf_forall_ge (hev.mono fun _ hx ↦ hu.eventually hx) hr
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.trans_le (measure_mono fun x hx ↦ hx.2 n hn)

/-- Let `G` be a monotone family of events indexed by sets of indices, and `S` a countable set of
indices such that `G S` is the union of the events `G F` over the finite subsets `F` of `S`. Then a
bound on `c * μ (G F)` which holds for every finite `F ⊆ S` also holds for `S`, by continuity from
below along the directed family of the `G F`. -/
theorem mul_measure_le_of_forall_finset {ι : Type*} {G : Set ι → Set X} (hG : Monotone G)
    {S : Set ι} (hS : S.Countable) (hGS : G S = ⋃ F : {F : Finset ι // ↑F ⊆ S}, G F.val)
    {c K : ℝ≥0∞} (h : ∀ F : Finset ι, ↑F ⊆ S → c * μ (G F) ≤ K) : c * μ (G S) ≤ K := by
  classical
  have hcount : {F : Finset ι | ↑F ⊆ S}.Countable := by
    simpa using (Set.countable_ofPred_finite_subset hS).preimage (Finset.coe_injective (α := ι))
  have : Countable {F : Finset ι // ↑F ⊆ S} := hcount.to_subtype
  have hdir : Directed (· ⊆ ·) fun F : {F : Finset ι // ↑F ⊆ S} ↦ G F.val :=
    fun F F' ↦ ⟨⟨F.val ∪ F'.val, by simpa using ⟨F.property, F'.property⟩⟩,
      hG (by simp), hG (by simp)⟩
  rw [hGS, hdir.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun F ↦ h F.val F.property

/-- Let `S` be a countable set of indices and `p i` a condition on points for each index `i`. A
bound on `c * μ {x | ∃ i ∈ F, p i x}` which holds for every finite `F ⊆ S` also holds for `S`. No
measurability is needed. -/
theorem mul_measure_exists_mem_le_of_forall_finset {ι : Type*} {p : ι → X → Prop} {S : Set ι}
    (hS : S.Countable) {c K : ℝ≥0∞}
    (h : ∀ F : Finset ι, ↑F ⊆ S → c * μ {x | ∃ i ∈ F, p i x} ≤ K) :
    c * μ {x | ∃ i ∈ S, p i x} ≤ K := by
  refine mul_measure_le_of_forall_finset (G := fun R ↦ {x | ∃ i ∈ R, p i x})
    (fun _ _ hR _ ⟨i, hi, hix⟩ ↦ ⟨i, hR hi, hix⟩) hS ?_ h
  ext x
  simp only [mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨i, hi, hix⟩ ↦ ⟨⟨{i}, by simpa using hi⟩, i, by simp, hix⟩,
    fun ⟨F, i, hi, hix⟩ ↦ ⟨i, F.property hi, hix⟩⟩

/-- If almost every path `t ↦ f t x` of a family of functions into an archimedean ordered semiring
is bounded above, then the measure of the set of points whose whole path lies below `n` tends to
the total mass `μ univ` as `n → ∞`. No measurability is needed. -/
theorem tendsto_measure_setOf_forall_le_natCast {T R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [Archimedean R] {f : T → X → R}
    (hbdd : ∀ᵐ x ∂μ, BddAbove (Set.range fun t ↦ f t x)) :
    Tendsto (fun n : ℕ ↦ μ {x | ∀ t, f t x ≤ n}) atTop (𝓝 (μ univ)) := by
  refine tendsto_measure_of_ae_eventually_mem (hbdd.mono fun x ⟨b, hb⟩ ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop N] with n hn t
  exact (hb ⟨t, rfl⟩).trans (hN.trans (Nat.mono_cast hn))

/-- **Continuity from below along a filter.** For a countably generated filter `l`, the complement
of the intersection `l.ker` of the members of `l` has measure the supremum of the measures of the
complements of the members of `l`. No measurability is needed. -/
theorem measure_compl_ker {l : Filter X} [l.IsCountablyGenerated] :
    μ l.kerᶜ = ⨆ s ∈ l, μ sᶜ := by
  refine le_antisymm ?_
    (iSup₂_le fun s hs ↦ measure_mono (compl_subset_compl.2 (sInter_subset_of_mem hs)))
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  have hker : l.kerᶜ = ⋃ n, (s n)ᶜ := by simp [hs.toHasBasis.ker]
  rw [hker, Monotone.measure_iUnion fun m n hmn ↦ compl_subset_compl.2 (hs.antitone hmn)]
  exact iSup_le fun n ↦ le_iSup₂_of_le (s n) (hs.mem n) le_rfl

end TauCeti
