/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.PavingAnalytic.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.Projection
public import TauCeti.Probability.Process.Filtration.Progressive
public import TauCeti.Probability.Process.Predictable.Time
public import Mathlib.Order.WellFoundedSet
import TauCeti.MeasureTheory.Capacity.Measure
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import TauCeti.Topology.Order.WithTop

/-!
# Debuts of analytic and progressive sets

The debut of a set in time × sample space is the infimum of its time fiber,
with infinity for an empty fiber. Time may be any conditionally complete linear order
with a bottom element, including nonnegative real time. The infimum need not belong to
the fiber, but it does when the fiber is well-founded and nonempty. Its strict sublevel
events are projections of the set restricted to an initial time interval.
The event that a set has a point strictly before a given time is such a projection on any
preordered time, where the infimum need not exist; its measurability is stated in that generality.
More precisely, for standard Borel time and a progressive set, the event that the set has a point at
a time in a measurable set `J` of times before or at `t` is null-measurable at time `t`. This needs
no topology on time, and covers the points strictly before `t` as well as those before or at `t`.

If time is second countable for its order topology, with its Borel σ-algebra, the debut of a subset
of time × sample space which is analytic for the paving of measurable sets, for instance a
measurable set, is null-measurable for every s-finite measure on the sample space. For its strict
sublevels, standard Borel time with measurable open sets and a closed order is enough. No filtration
is involved.

The debut is also attained when the fiber is nonempty and closed for the order topology, and when
the debut is a time isolated from the right.

For standard Borel time with measurable open sets and a closed order, a progressive set's
strict debut sublevels at time `t` are null-measurable with respect to `P.trim (ℱ.le t)`
for any s-finite measure `P`. When these trimmed measures are complete
(in particular, when `ℱ.IsComplete P`), the sublevels are measurable in the current sigma
algebra. For standard Borel time with a first-countable order topology, right continuity
of the filtration then makes the debut a stopping time. This proof uses measurable
projection alone and does not select a point of the set or use an
optional/predictable section theorem.

When the debut is attained wherever it is finite, its graph consists of the points of the set
which are not strictly after the debut. For standard Borel time with measurable closed initial
segments, a progressive set containing the graph of its debut has a stopping time as debut as soon
as the trimmed measures are complete, without right continuity. If
moreover the set is predictable and time is second countable for its order topology, the debut is a
predictable time. This last statement needs no measurable structure on time.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, Chapters I–IV,
  North-Holland, 1978, Chapter IV, Theorem 50 (the debut theorem).

## Provenance

The statements about analytic sets, closed fibers and times isolated from the right are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Lorenzo Luccioli: file
`BrownianMotion/Choquet/Debut.lean` by Lorenzo Luccioli and Rémy Degenne, declarations
`IsPavingAnalytic.nullMeasurableSet_debut_lt`, `IsPavingAnalytic.nullMeasurable_debut`,
`debut_mem_of_isClosed` and `debut_eq_iff_of_nhdsGT_eq_bot`. That project considers the debut after
a given time. The measurability proofs follow the same route, by projection of the strict sublevels,
and the proofs for closed fibers and times isolated from the right are different.

The predictability of the debut, `MeasurableSet.isPredictableTime_debut`, is adapted from the same
commit, Copyright (c) 2026 Rémy Degenne: file `BrownianMotion/GeneralTheory/JumpTimes.lean` by Rémy
Degenne, declaration `isPredictableTime_debut_bot`.
-/

public section

open Set MeasureTheory
open scoped Topology

namespace TauCeti

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι]

/-- The first possible time in a set's time fiber. Empty fibers have debut infinity;
the infimum need not be attained. -/
noncomputable def debut (s : Set (ι × Ω)) (ω : Ω) : WithTop ι :=
  ⨅ t : ι, ⨅ (_ : (t, ω) ∈ s), (t : WithTop ι)

/-- The debut is the infimum of the times in its fiber. -/
theorem debut_def (s : Set (ι × Ω)) (ω : Ω) :
    debut s ω = ⨅ t : ι, ⨅ (_ : (t, ω) ∈ s), (t : WithTop ι) := (rfl)

/-- Strict debut sublevels mean that the fiber has a point strictly before the threshold. -/
theorem debut_lt_iff {s : Set (ι × Ω)} {ω : Ω} {a : WithTop ι} :
    debut s ω < a ↔ ∃ u : ι, (u : WithTop ι) < a ∧ (u, ω) ∈ s := by
  simp only [debut, iInf_lt_iff]
  tauto

/-- At a finite threshold, strict debut sublevels are witnessed by an earlier time. -/
theorem debut_lt_coe_iff {s : Set (ι × Ω)} {ω : Ω} {t : ι} :
    debut s ω < t ↔ ∃ u < t, (u, ω) ∈ s := by
  simp [debut_lt_iff]

/-- The debut is no later than any point in its time fiber. -/
theorem debut_le_of_mem {s : Set (ι × Ω)} {ω : Ω} {t : ι}
    (ht : (t, ω) ∈ s) : debut s ω ≤ t :=
  iInf_le_of_le t (iInf_le _ ht)

/-- A lower bound for the debut is exactly a lower bound for every time in its fiber. -/
theorem le_debut_iff {s : Set (ι × Ω)} {ω : Ω} {a : WithTop ι} :
    a ≤ debut s ω ↔ ∀ t : ι, (t, ω) ∈ s → a ≤ t := by
  simp only [debut, le_iInf_iff]

/-- The debut of a union is the minimum of the two debuts. -/
@[simp]
theorem debut_union (s r : Set (ι × Ω)) : debut (s ∪ r) = debut s ⊓ debut r := by
  funext ω
  simp only [debut, mem_union, iInf_or]
  exact iInf_inf_eq

/-- The debut of a union is the infimum of the debuts. -/
@[simp]
theorem debut_iUnion {κ : Sort*} (s : κ → Set (ι × Ω)) :
    debut (⋃ i, s i) = ⨅ i, debut (s i) := by
  funext ω
  simp only [iInf_apply, debut, mem_iUnion, iInf_exists]
  rw [iInf_comm]

/-- A fiber has infinite debut exactly when it is empty. -/
@[simp]
theorem debut_eq_top_iff {s : Set (ι × Ω)} {ω : Ω} :
    debut s ω = ⊤ ↔ ∀ t, (t, ω) ∉ s := by
  rw [← top_le_iff, le_debut_iff]
  simp

/-- A fiber has finite debut exactly when it is nonempty. -/
theorem debut_ne_top_iff {s : Set (ι × Ω)} {ω : Ω} :
    debut s ω ≠ ⊤ ↔ ∃ t, (t, ω) ∈ s := by
  simp

/-- If the time fiber has a least element, the debut is that element. -/
theorem debut_eq_of_isLeast {s : Set (ι × Ω)} {ω : Ω} {t : ι}
    (h : IsLeast {u | (u, ω) ∈ s} t) : debut s ω = t :=
  le_antisymm (debut_le_of_mem h.1) (le_debut_iff.mpr fun _ hu ↦ WithTop.coe_le_coe.mpr (h.2 hu))

/-- A finite debut of a well-founded time fiber is attained: it is the least element of the
fiber. This applies in particular to fibers having finitely many points before each of their points,
by `Set.IsPWO.of_finite_inter_Iic`. -/
theorem isLeast_of_debut_eq {s : Set (ι × Ω)} {ω : Ω} {t : ι}
    (hs : {u | (u, ω) ∈ s}.IsWF) (h : debut s ω = t) : IsLeast {u | (u, ω) ∈ s} t := by
  have hne : {u | (u, ω) ∈ s}.Nonempty := debut_ne_top_iff.1 (h ▸ WithTop.coe_ne_top)
  have hmin : IsLeast {u | (u, ω) ∈ s} (hs.min hne) :=
    ⟨hs.min_mem hne, fun _ hu ↦ hs.min_le hne hu⟩
  rwa [WithTop.coe_injective (h.symm.trans (debut_eq_of_isLeast hmin))]

/-- If the time fibers of `s` are well-founded, `s` contains the graph of its debut. -/
theorem stochGraph_debut_subset {s : Set (ι × Ω)} (hs : ∀ ω, {u | (u, ω) ∈ s}.IsWF) :
    stochGraph (debut s) ⊆ s :=
  fun p hp ↦ (isLeast_of_debut_eq (hs p.2) (mem_stochGraph.1 hp).symm).1

/-- A finite debut of a time fiber which is closed for the order topology is attained: it is the
least element of the fiber. -/
theorem isLeast_of_debut_eq_of_isClosed [TopologicalSpace ι] [OrderTopology ι] {s : Set (ι × Ω)}
    {ω : Ω} {t : ι} (hs : IsClosed {u | (u, ω) ∈ s}) (h : debut s ω = t) :
    IsLeast {u | (u, ω) ∈ s} t := by
  have hne : {u | (u, ω) ∈ s}.Nonempty := debut_ne_top_iff.1 (h ▸ WithTop.coe_ne_top)
  have hmin := hs.isLeast_csInf hne (OrderBot.bddBelow _)
  rwa [WithTop.coe_injective (h.symm.trans (debut_eq_of_isLeast hmin))]

/-- If the time fibers of `s` are closed for the order topology, `s` contains the graph of its
debut. -/
theorem stochGraph_debut_subset_of_isClosed [TopologicalSpace ι] [OrderTopology ι]
    {s : Set (ι × Ω)} (hs : ∀ ω, IsClosed {u | (u, ω) ∈ s}) : stochGraph (debut s) ⊆ s :=
  fun p hp ↦ (isLeast_of_debut_eq_of_isClosed (hs p.2) (mem_stochGraph.1 hp).symm).1

/-- At a time `t` isolated from the right, the debut is at most `t` if and only if some point of the
time fiber is. -/
theorem debut_le_coe_iff_of_nhdsGT_eq_bot [TopologicalSpace ι] [OrderTopology ι] {s : Set (ι × Ω)}
    {ω : Ω} {t : ι} (ht : 𝓝[>] t = ⊥) : debut s ω ≤ t ↔ ∃ u ≤ t, (u, ω) ∈ s := by
  rw [debut_def]
  refine (WithTop.biInf_le_coe_iff_of_nhdsGT_eq_bot (s := {u | (u, ω) ∈ s}) ht).trans ?_
  simp only [WithTop.coe_le_coe, mem_ofPred_eq, and_comm]

/-- The debut is equal to a time isolated from the right if and only if this time is the least
element of the time fiber. -/
theorem debut_eq_coe_iff_isLeast_of_nhdsGT_eq_bot [TopologicalSpace ι] [OrderTopology ι]
    {s : Set (ι × Ω)} {ω : Ω} {t : ι} (ht : 𝓝[>] t = ⊥) :
    debut s ω = t ↔ IsLeast {u | (u, ω) ∈ s} t := by
  refine ⟨fun h ↦ ?_, debut_eq_of_isLeast⟩
  have hle : t ∈ lowerBounds {u | (u, ω) ∈ s} :=
    fun u hu ↦ WithTop.coe_le_coe.1 (h ▸ debut_le_of_mem hu)
  obtain ⟨u, hut, hu⟩ := (debut_le_coe_iff_of_nhdsGT_eq_bot ht).1 h.le
  exact ⟨hut.antisymm (hle hu) ▸ hu, hle⟩

/-- If `s` contains the graph of its debut, that is if the debut is attained wherever it is finite,
this graph consists of the points of `s` which are not strictly after the debut. The hypothesis
holds for well-founded time fibers by `TauCeti.stochGraph_debut_subset`, and for closed time fibers
by `TauCeti.stochGraph_debut_subset_of_isClosed`. -/
theorem stochGraph_debut {s : Set (ι × Ω)} (hs : stochGraph (debut s) ⊆ s) :
    stochGraph (debut s) = s \ stochIoo (debut s) fun _ ↦ ⊤ := by
  ext ⟨t, ω⟩
  simp only [stochIoo_top_eq, mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h ↦ ⟨hs h, (mem_stochGraph.1 h).le⟩,
    fun h ↦ mem_stochGraph.2 (h.2.antisymm (debut_le_of_mem h.1))⟩

/-- Enlarging a time fiber can only bring its debut earlier. -/
theorem debut_le_debut {s r : Set (ι × Ω)} {ω : Ω}
    (h : ∀ t, (t, ω) ∈ s → (t, ω) ∈ r) : debut r ω ≤ debut s ω :=
  le_debut_iff.mpr fun _ ht ↦ debut_le_of_mem (h _ ht)

/-- Enlarging a set can only bring its debut earlier. -/
theorem debut_anti : Antitone (debut (ι := ι) (Ω := Ω)) :=
  fun _ _ hsr _ ↦ debut_le_debut fun _ ht ↦ hsr ht

/-- The debut of the empty set is infinity. -/
@[simp]
theorem debut_empty : debut (∅ : Set (ι × Ω)) = fun _ ↦ ⊤ := by
  funext ω
  simp

/-- The debut of a deterministic closed ray is its endpoint. -/
@[simp]
theorem debut_Ici_prod_univ (a : ι) :
    debut (Ici a ×ˢ (univ : Set Ω)) = fun _ ↦ (a : WithTop ι) := by
  funext ω
  apply le_antisymm
  · exact debut_le_of_mem ⟨le_rfl, mem_univ _⟩
  · exact le_iInf fun t ↦ le_iInf fun ht ↦ WithTop.coe_le_coe.mpr ht.1

/-- The debut of the whole space is the bottom time. -/
@[simp]
theorem debut_univ : debut (univ : Set (ι × Ω)) = fun _ ↦ (⊥ : WithTop ι) := by
  simpa using (debut_Ici_prod_univ (Ω := Ω) (⊥ : ι))

/-- The début of the stochastic interval `[[σ, τ[[` is the restriction of `σ` to the event
`{σ < τ}`. -/
@[simp]
theorem debut_stochIco (σ τ : Ω → WithTop ι) :
    debut (stochIco σ τ) = fun ω ↦ if σ ω < τ ω then σ ω else ⊤ := by
  ext1 ω
  split_ifs with h
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    exact le_antisymm (hs ▸ debut_le_of_mem (mem_stochIco.2 ⟨hs.ge, hs ▸ h⟩))
      (le_debut_iff.2 fun t ht ↦ (mem_stochIco.1 ht).1)
  · exact debut_eq_top_iff.2 fun t ht ↦ h ((mem_stochIco.1 ht).1.trans_lt (mem_stochIco.1 ht).2)

/-! ### Debuts of analytic sets -/

section Analytic

variable [TopologicalSpace ι] [MeasurableSpace ι] {mΩ : MeasurableSpace Ω} {s : Set (ι × Ω)}

/-- For standard Borel time with measurable open sets and a closed order, the strict sublevels of
the debut of an analytic set, for the paving of measurable sets of `ι × Ω`, are null-measurable for
every s-finite measure. -/
theorem IsPavingAnalytic.nullMeasurableSet_debut_lt [OrderClosedTopology ι]
    [OpensMeasurableSpace ι] [StandardBorelSpace ι]
    (hs : IsPavingAnalytic {A | MeasurableSet A} s) (P : Measure Ω) [SFinite P] (a : WithTop ι) :
    NullMeasurableSet {ω | debut s ω < a} P := by
  have ha : MeasurableSet ((↑) ⁻¹' Iio a : Set ι) := by
    induction a with
    | top => simp
    | coe t => simp
  have heq : {ω | debut s ω < a} =
      Prod.snd '' ((Prod.fst ⁻¹' ((↑) ⁻¹' Iio a : Set ι)) ∩ s) := by
    ext ω
    simp [debut_lt_iff]
  rw [heq]
  exact ((isPavingAnalytic_of_mem (ha.preimage measurable_fst)).inter hs).nullMeasurableSet_snd

variable [OrderTopology ι] [SecondCountableTopology ι] [BorelSpace ι]

/-- The debut of an analytic set, for the paving of measurable sets of `ι × Ω`, is null-measurable
for every s-finite measure. -/
theorem IsPavingAnalytic.nullMeasurable_debut
    (hs : IsPavingAnalytic {A | MeasurableSet A} s) (P : Measure Ω) [SFinite P] :
    NullMeasurable (debut s) P :=
  have := polishSpace_of_compactIccSpace ι
  nullMeasurable_of_Iio fun a ↦ hs.nullMeasurableSet_debut_lt P a

/-- The debut of a measurable set of `ι × Ω` is null-measurable for every s-finite measure. -/
theorem _root_.MeasurableSet.nullMeasurable_debut (hs : MeasurableSet s) (P : Measure Ω)
    [SFinite P] : NullMeasurable (debut s) P :=
  (isPavingAnalytic_of_mem hs).nullMeasurable_debut P

end Analytic

end TauCeti

namespace MeasurableSet

open TauCeti

section Preorder

variable {ι Ω : Type*} [Preorder ι] [MeasurableSpace ι] [StandardBorelSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  {P : Measure Ω} [SFinite P] {s : Set (ι × Ω)}

/-- For standard Borel time, the event that a progressive set has a point at a time in a measurable
set `J` of times before or at `t` is null-measurable for the s-finite measure `P` trimmed to the
sigma algebra at time `t`. No topology on time and no usual conditions are needed. -/
theorem nullMeasurableSet_exists_mem (hs : MeasurableSet[ℱ.progressive] s) {J : Set ι}
    (hJ : MeasurableSet J) {t : ι} (hJt : J ⊆ Iic t) :
    @NullMeasurableSet Ω (ℱ t) {ω | ∃ u ∈ J, (u, ω) ∈ s} (P.trim (ℱ.le t)) := by
  have hs' := (ℱ.measurableSet_progressive_iff.mp hs) t
  have : @SFinite Ω (ℱ t) (P.trim (ℱ.le t)) := by
    rw [trim_eq_map]
    infer_instance
  let : MeasurableSpace Ω := ℱ t
  let : StandardBorelSpace J := hJ.standardBorel
  have he : {ω | ∃ u ∈ J, (u, ω) ∈ s} =
      Prod.snd '' ((fun p : J × Ω ↦ ((p.1 : ι), p.2)) ⁻¹' s) := by
    ext ω
    simp
  rw [he]
  exact (hs'.preimage
    ((measurable_inclusion hJt).prodMap measurable_id)).nullMeasurableSet_image_snd

/-- For standard Borel time, the event that a progressive set has a point before or at a time `t`
whose closed initial segment is measurable is null-measurable for the s-finite measure `P` trimmed
to the current sigma algebra. No usual conditions are needed. -/
theorem nullMeasurableSet_exists_le (hs : MeasurableSet[ℱ.progressive] s) {t : ι}
    (ht : MeasurableSet (Iic t)) :
    @NullMeasurableSet Ω (ℱ t) {ω | ∃ u ≤ t, (u, ω) ∈ s} (P.trim (ℱ.le t)) :=
  hs.nullMeasurableSet_exists_mem ht Subset.rfl

/-- For standard Borel time, the event that a progressive set has a point before or at a time `t`
whose closed initial segment is measurable is measurable at time `t` if the s-finite measure `P`
trimmed to `ℱ t` is complete, in particular under `ℱ.IsComplete P`. -/
theorem measurableSet_exists_le (hs : MeasurableSet[ℱ.progressive] s) (P : Measure Ω)
    [SFinite P] (t : ι) [(P.trim (ℱ.le t)).IsComplete] (ht : MeasurableSet (Iic t)) :
    MeasurableSet[ℱ t] {ω | ∃ u ≤ t, (u, ω) ∈ s} :=
  (hs.nullMeasurableSet_exists_le (P := P) ht).measurable_of_complete

variable [TopologicalSpace ι] [OrderClosedTopology ι] [OpensMeasurableSpace ι]

/-- For standard Borel time with measurable open sets and a closed order, the event that a
progressive set has a point strictly before time `t` is null-measurable for the s-finite measure
`P` trimmed to the current sigma algebra. No usual conditions are needed. -/
theorem nullMeasurableSet_exists_lt (hs : MeasurableSet[ℱ.progressive] s) (t : ι) :
    @NullMeasurableSet Ω (ℱ t) {ω | ∃ u < t, (u, ω) ∈ s} (P.trim (ℱ.le t)) := by
  have hIio : MeasurableSet (Iio t) := by
    have h : Iio t = Iic t \ Ici t := by
      ext u
      simp [lt_iff_le_not_ge]
    exact h ▸ measurableSet_Iic.diff measurableSet_Ici
  exact hs.nullMeasurableSet_exists_mem hIio Iio_subset_Iic_self

/-- For standard Borel time with measurable open sets and a closed order, the event that a
progressive set has a point strictly before time `t` is measurable at time `t` if the s-finite
measure `P` trimmed to `ℱ t` is complete, in particular under `ℱ.IsComplete P`. -/
theorem measurableSet_exists_lt (hs : MeasurableSet[ℱ.progressive] s) (P : Measure Ω)
    [SFinite P] (t : ι) [(P.trim (ℱ.le t)).IsComplete] :
    MeasurableSet[ℱ t] {ω | ∃ u < t, (u, ω) ∈ s} :=
  (hs.nullMeasurableSet_exists_lt (P := P) t).measurable_of_complete

end Preorder

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  {P : Measure Ω} [SFinite P] {s : Set (ι × Ω)}

/-- For standard Borel time with measurable open sets and a closed order, a progressive
set's strict debut sublevel is null-measurable for the s-finite measure `P` trimmed to the
current sigma algebra. No usual conditions are needed. -/
theorem nullMeasurableSet_debut_lt [OrderClosedTopology ι]
    (hs : MeasurableSet[ℱ.progressive] s) (t : ι) :
    @NullMeasurableSet Ω (ℱ t) {ω | debut s ω < t} (P.trim (ℱ.le t)) := by
  simpa only [debut_lt_coe_iff] using hs.nullMeasurableSet_exists_lt t

/-- For standard Borel time with measurable open sets and a closed order, a progressive
set's strict debut sublevel is measurable at time `t` if the s-finite measure `P` trimmed
to `ℱ t` is complete, in particular under `ℱ.IsComplete P`. -/
theorem measurableSet_debut_lt [OrderClosedTopology ι]
    (hs : MeasurableSet[ℱ.progressive] s) (P : Measure Ω)
    [SFinite P] (t : ι) [(P.trim (ℱ.le t)).IsComplete] :
    MeasurableSet[ℱ t] {ω | debut s ω < t} :=
  (hs.nullMeasurableSet_debut_lt (P := P) t).measurable_of_complete

/-- **The debut theorem.** For standard Borel time with measurable open sets and a
first-countable order topology, a right-continuous filtration with complete trims of an
s-finite measure `P` makes every progressive set's debut a stopping time. In particular,
`ℱ.IsComplete P` supplies the required trim completeness. No graph point or section is asserted. -/
theorem isStoppingTime_debut [OrderTopology ι] [FirstCountableTopology ι]
    (hs : MeasurableSet[ℱ.progressive] s) (P : Measure Ω)
    [SFinite P] [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete] :
    IsStoppingTime ℱ (debut s) := by
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous'
    (fun t ↦ hs.measurableSet_debut_lt P t) fun t ht ↦ ?_
  have he : {ω | debut s ω ≤ t} = {ω | ∃ u ≤ t, (u, ω) ∈ s} :=
    Set.ext fun _ ↦ debut_le_coe_iff_of_nhdsGT_eq_bot ht
  have hle : MeasurableSet[ℱ t] {ω | debut s ω ≤ t} :=
    he ▸ hs.measurableSet_exists_le P t measurableSet_Iic
  convert hle.diff (hs.measurableSet_debut_lt P t) using 1
  ext ω
  simp only [mem_ofPred_eq, mem_sdiff, not_lt, le_antisymm_iff]

omit [TopologicalSpace ι] [OpensMeasurableSpace ι] in
/-- If a progressive set contains the graph of its debut, that is if the debut is attained wherever
it is finite, the debut is a stopping time, for standard Borel time with measurable closed initial
segments and a filtration with complete trims of an s-finite measure `P`, in particular under
`ℱ.IsComplete P`. No topology on time and no right continuity are needed. -/
theorem isStoppingTime_debut_of_stochGraph_subset
    (hs : MeasurableSet[ℱ.progressive] s) (hs_graph : stochGraph (debut s) ⊆ s)
    (hIic : ∀ t : ι, MeasurableSet (Iic t)) (P : Measure Ω)
    [SFinite P] [∀ t, (P.trim (ℱ.le t)).IsComplete] :
    IsStoppingTime ℱ (debut s) := by
  intro t
  convert hs.measurableSet_exists_le P t (hIic t) using 1
  ext ω
  refine ⟨fun h ↦ ?_, fun ⟨u, hut, hu⟩ ↦ (debut_le_of_mem hu).trans (WithTop.coe_le_coe.2 hut)⟩
  obtain ⟨u, hu, hut⟩ := WithTop.le_coe_iff.1 h
  exact ⟨u, hut, hs_graph (mem_stochGraph.2 hu.symm)⟩

omit [MeasurableSpace ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι] in
/-- If a predictable set contains the graph of its debut, that is if the debut is attained wherever
it is finite, the debut is a predictable time, for a filtration with complete trims of an s-finite
measure `P`, in particular under `ℱ.IsComplete P`. No right continuity is needed. -/
theorem isPredictableTime_debut [OrderTopology ι] [SecondCountableTopology ι]
    (hs : MeasurableSet[ℱ.predictable] s) (hs_graph : stochGraph (debut s) ⊆ s) (P : Measure Ω)
    [SFinite P] [∀ t, (P.trim (ℱ.le t)).IsComplete] :
    IsPredictableTime ℱ (debut s) := by
  borelize ι
  have := polishSpace_of_compactIccSpace ι
  have hτ :=
    (ℱ.predictable_le_progressive _ hs).isStoppingTime_debut_of_stochGraph_subset
      hs_graph (fun _ ↦ measurableSet_Iic) P
  rw [isPredictableTime_iff_measurableSet_stochGraph hτ, stochGraph_debut hs_graph,
    stochIoo_top_eq]
  exact hs.diff hτ.measurableSet_predictable_lt

end MeasurableSet
