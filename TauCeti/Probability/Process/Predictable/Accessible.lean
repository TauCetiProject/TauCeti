/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Time
public import TauCeti.MeasureTheory.MeasurableSpace.Collapse
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Process.Stopping

/-!
# Accessible and totally inaccessible stopping times

A stopping time is accessible (`MeasureTheory.IsAccessibleTime`) if its graph is covered by the
graphs of countably many predictable times. It is totally inaccessible for a measure `P`
(`MeasureTheory.IsTotallyInaccessibleTime`) if it is almost surely different from every predictable
time where it is finite. Intuitively, the values of an accessible time can be foreseen, up to a
countable choice, while a totally inaccessible time always comes as a surprise. The two notions
separate the jumps of an adapted càdlàg process into those which occur at predictable times and
those, like the jumps of a Poisson process, which do not.

## Main statements

* `MeasureTheory.exists_isPredictableTime_pairwise_disjoint_stochGraph`: countably many predictable
  times can be replaced by predictable times with pairwise disjoint graphs and the same union of
  graphs. In particular the graph of an accessible time is covered by disjoint graphs of predictable
  times (`MeasureTheory.IsAccessibleTime.exists_pairwise_disjoint`).
* `MeasureTheory.IsTotallyInaccessibleTime.measure_snd_image_inter_eq_zero`: the graphs of a totally
  inaccessible time and of an accessible time meet in an evanescent set.
* `MeasureTheory.IsStoppingTime.exists_isAccessibleTime_isTotallyInaccessibleTime`: for an s-finite
  measure, every stopping time `τ` splits along an event `A ∈ 𝓕_τ` into an accessible part `τ_A` and
  a totally inaccessible part `τ_{Aᶜ}`. The event `A` is almost surely unique on `{τ < ∞}`
  (`MeasureTheory.measure_symmDiff_inter_eq_zero_of_isAccessibleTime`).
* `Measure.exists_isAccessibleTime_or_isTotallyInaccessibleTime_iUnion_stochGraph_eq`:
  for an s-finite measure, countably many stopping times can be replaced by stopping times with
  pairwise disjoint graphs and the same union of graphs, each of them accessible or totally
  inaccessible.
* `Measure.exists_isPredictableTime_isTotallyInaccessibleTime_iUnion_stochGraph_subset`:
  for an s-finite measure, the graphs of countably many stopping times are also covered by the
  pairwise disjoint graphs of countably many predictable times and countably many totally
  inaccessible times, the latter contained in the union of the given graphs.

Throughout, the time set is a preorder with a least element. The disjoint covers, the existence of
the decomposition and the two results on countable families assume moreover that it is linearly
ordered, with a second-countable order topology.

If the time set is linearly ordered with a first-countable order topology, a stopping time with
countably many values is accessible, so on a countable linearly ordered time set, such as `ℕ`, all
stopping times are (`MeasureTheory.IsStoppingTime.isAccessibleTime_of_countable`). In contrast,
if the time set is linearly ordered with an order-closed topology whose open sets are measurable, a
random time with an atomless law is totally inaccessible for the filtration in which all that is
known at each time before it occurs is that it has not occurred yet
(`MeasureTheory.exists_isTotallyInaccessibleTime_coe`).

No completeness or right continuity of the filtration is assumed.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter IV, §3.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982,
  Sections 7.3 and 7.6.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/AccessibleTime.lean` by Rémy Degenne, for the disjoint covers, the
intersections of graphs and the uniqueness of the decomposition. The definitions of
`IsAccessibleTime` and `IsTotallyInaccessibleTime` follow file
`BrownianMotion/StochasticIntegral/PredictableTime.lean` by Etienne Marion; no code of that file was
copied, and the proof of the existence of the decomposition is written from the mathematics.
-/

public section

open Filter Set
open scoped Function symmDiff

namespace MeasureTheory

variable {ι Ω κ : Type*} {m : MeasurableSpace Ω}

section Preorder

variable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι m} {σ τ : Ω → WithTop ι} {P : Measure Ω}
  {A B : Set Ω}

/-- A stopping time is accessible if its graph is covered by the graphs of countably many
predictable times. -/
structure IsAccessibleTime (𝓕 : Filtration ι m) (τ : Ω → WithTop ι) : Prop where
  /-- An accessible time is a stopping time. -/
  isStoppingTime : IsStoppingTime 𝓕 τ
  /-- The graph of an accessible time is covered by the graphs of a sequence of predictable
  times. -/
  exists_stochGraph_subset_iUnion : ∃ σ : ℕ → Ω → WithTop ι,
    (∀ n, IsPredictableTime 𝓕 (σ n)) ∧ stochGraph τ ⊆ ⋃ n, stochGraph (σ n)

/-- A stopping time `τ` is totally inaccessible for a measure `P` if `P {σ = τ < ∞} = 0` for every
predictable time `σ`. -/
structure IsTotallyInaccessibleTime (𝓕 : Filtration ι m) (τ : Ω → WithTop ι) (P : Measure Ω) :
    Prop where
  /-- A totally inaccessible time is a stopping time. -/
  isStoppingTime : IsStoppingTime 𝓕 τ
  /-- Where it is finite, a totally inaccessible time is almost surely different from any given
  predictable time. -/
  measure_eq_ne_top_eq_zero : ∀ σ, IsPredictableTime 𝓕 σ → P {ω | σ ω = τ ω ∧ τ ω ≠ ⊤} = 0

/-! ### Accessible times -/

/-- A predictable time is accessible. -/
theorem IsPredictableTime.isAccessibleTime (hτ : IsPredictableTime 𝓕 τ) : IsAccessibleTime 𝓕 τ :=
  ⟨hτ.isStoppingTime, fun _ ↦ τ, fun _ ↦ hτ, (iUnion_const _).ge⟩

/-- A stopping time whose graph is covered by the graphs of countably many accessible times is
accessible. -/
theorem IsStoppingTime.isAccessibleTime_of_stochGraph_subset_iUnion [Countable κ]
    {ρ : κ → Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (hρ : ∀ k, IsAccessibleTime 𝓕 (ρ k))
    (h : stochGraph τ ⊆ ⋃ k, stochGraph (ρ k)) : IsAccessibleTime 𝓕 τ := by
  choose σ hσ hρσ using fun k ↦ (hρ k).exists_stochGraph_subset_iUnion
  obtain ⟨π, hπ, hπσ⟩ := exists_seq_forall_iUnion_stochGraph_eq (IsPredictableTime.top 𝓕)
    fun q : κ × ℕ ↦ hσ q.1 q.2
  refine ⟨hτ, π, hπ, h.trans (iUnion_subset fun k ↦ (hρσ k).trans ?_)⟩
  rw [hπσ]
  exact iUnion_subset fun n ↦ subset_iUnion (fun q : κ × ℕ ↦ stochGraph (σ q.1 q.2)) (k, n)

/-- The restriction of an accessible time `τ` to an event known at `τ`, equal to `⊤` elsewhere, is
accessible. -/
theorem IsAccessibleTime.piecewise_top [DecidablePred (· ∈ A)] (hτ : IsAccessibleTime 𝓕 τ)
    (hA : MeasurableSet[hτ.isStoppingTime.measurableSpace] A) :
    IsAccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤) :=
  (hτ.isStoppingTime.piecewise_top hA).isAccessibleTime_of_stochGraph_subset_iUnion
    (κ := Unit) (fun _ ↦ hτ) (by simp [stochGraph_piecewise_top, iUnion_const])

/-! ### Totally inaccessible times -/

/-- The graph of a totally inaccessible time meets the graph of a predictable time in an evanescent
set. -/
theorem IsTotallyInaccessibleTime.measure_snd_image_inter_stochGraph_eq_zero
    (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hσ : IsPredictableTime 𝓕 σ) :
    P (Prod.snd '' (stochGraph τ ∩ stochGraph σ)) = 0 := by
  rw [inter_comm, snd_image_stochGraph_inter_stochGraph]
  exact hτ.measure_eq_ne_top_eq_zero σ hσ

/-- The graph of a totally inaccessible time meets the graph of an accessible time in an evanescent
set. -/
theorem IsTotallyInaccessibleTime.measure_snd_image_inter_eq_zero
    (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hσ : IsAccessibleTime 𝓕 σ) :
    P (Prod.snd '' (stochGraph τ ∩ stochGraph σ)) = 0 := by
  obtain ⟨ρ, hρ, hσρ⟩ := hσ.exists_stochGraph_subset_iUnion
  refine measure_mono_null (image_mono (inter_subset_inter_right _ hσρ)) ?_
  rw [inter_iUnion, image_iUnion]
  exact measure_iUnion_null fun n ↦ hτ.measure_snd_image_inter_stochGraph_eq_zero (hρ n)

/-- A stopping time which is both accessible and totally inaccessible is almost surely infinite. -/
theorem IsTotallyInaccessibleTime.measure_ne_top_eq_zero_of_isAccessibleTime
    (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hτ' : IsAccessibleTime 𝓕 τ) :
    P {ω | τ ω ≠ ⊤} = 0 := by
  simpa using hτ.measure_snd_image_inter_eq_zero hτ'

/-- An almost surely infinite stopping time is totally inaccessible. -/
theorem IsStoppingTime.isTotallyInaccessibleTime_of_measure_ne_top_eq_zero
    (hτ : IsStoppingTime 𝓕 τ) (h : P {ω | τ ω ≠ ⊤} = 0) : IsTotallyInaccessibleTime 𝓕 τ P :=
  ⟨hτ, fun _ _ ↦ measure_mono_null (fun _ hω ↦ hω.2) h⟩

/-- An accessible time is totally inaccessible if and only if it is almost surely infinite. -/
theorem IsAccessibleTime.isTotallyInaccessibleTime_iff (hτ : IsAccessibleTime 𝓕 τ) :
    IsTotallyInaccessibleTime 𝓕 τ P ↔ P {ω | τ ω ≠ ⊤} = 0 :=
  ⟨fun h ↦ h.measure_ne_top_eq_zero_of_isAccessibleTime hτ,
    hτ.isStoppingTime.isTotallyInaccessibleTime_of_measure_ne_top_eq_zero⟩

/-- A stopping time whose graph is contained in the graph of a totally inaccessible time is totally
inaccessible. -/
theorem IsTotallyInaccessibleTime.of_stochGraph_subset (hτ : IsTotallyInaccessibleTime 𝓕 τ P)
    (hσ : IsStoppingTime 𝓕 σ) (h : stochGraph σ ⊆ stochGraph τ) :
    IsTotallyInaccessibleTime 𝓕 σ P := by
  refine ⟨hσ, fun π hπ ↦ ?_⟩
  rw [← snd_image_stochGraph_inter_stochGraph, inter_comm]
  exact measure_mono_null (image_mono (inter_subset_inter_left _ h))
    (hτ.measure_snd_image_inter_stochGraph_eq_zero hπ)

/-- The restriction of a totally inaccessible time `τ` to an event known at `τ`, equal to `⊤`
elsewhere, is totally inaccessible. -/
theorem IsTotallyInaccessibleTime.piecewise_top [DecidablePred (· ∈ A)]
    (hτ : IsTotallyInaccessibleTime 𝓕 τ P)
    (hA : MeasurableSet[hτ.isStoppingTime.measurableSpace] A) :
    IsTotallyInaccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤) P :=
  hτ.of_stochGraph_subset (hτ.isStoppingTime.piecewise_top hA) (by simp [stochGraph_piecewise_top])

/-! ### Uniqueness of the decomposition -/

/-- If the restriction of `τ` to `A` is accessible and its restriction to `Bᶜ` is totally
inaccessible, then `A` is almost surely contained in `B` on `{τ < ∞}`. -/
theorem measure_sdiff_inter_eq_zero_of_isAccessibleTime [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ Bᶜ)] (hA : IsAccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤))
    (hB : IsTotallyInaccessibleTime 𝓕 (Bᶜ.piecewise τ fun _ ↦ ⊤) P) :
    P ((A \ B) ∩ {ω | τ ω ≠ ⊤}) = 0 := by
  refine measure_mono_null (fun ω hω ↦ ?_) (hB.measure_snd_image_inter_eq_zero hA)
  rw [snd_image_stochGraph_inter_stochGraph]
  have hωB : ω ∈ Bᶜ := hω.1.2
  simpa [hω.1.1, hωB] using hω.2

/-- **Uniqueness of the decomposition** of a stopping time into an accessible part and a totally
inaccessible part. If `τ_A` and `τ_B` are accessible while `τ_{Aᶜ}` and `τ_{Bᶜ}` are totally
inaccessible, then `A` and `B` coincide almost surely on `{τ < ∞}`. Here `τ_A` is equal to `τ` on
`A` and to `⊤` elsewhere. -/
theorem measure_symmDiff_inter_eq_zero_of_isAccessibleTime [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ Aᶜ)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ Bᶜ)]
    (hA : IsAccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤))
    (hAc : IsTotallyInaccessibleTime 𝓕 (Aᶜ.piecewise τ fun _ ↦ ⊤) P)
    (hB : IsAccessibleTime 𝓕 (B.piecewise τ fun _ ↦ ⊤))
    (hBc : IsTotallyInaccessibleTime 𝓕 (Bᶜ.piecewise τ fun _ ↦ ⊤) P) :
    P ((A ∆ B) ∩ {ω | τ ω ≠ ⊤}) = 0 := by
  rw [symmDiff_def, union_inter_distrib_right]
  exact measure_union_null (measure_sdiff_inter_eq_zero_of_isAccessibleTime hA hBc)
    (measure_sdiff_inter_eq_zero_of_isAccessibleTime hB hAc)

end Preorder

/-! ### Stopping times with countably many values -/

section CountableRange

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι m} {τ : Ω → WithTop ι}

/-- A stopping time with countably many values is accessible, since constant times are
predictable. -/
theorem IsStoppingTime.isAccessibleTime_of_countable_range [TopologicalSpace ι] [OrderTopology ι]
    [FirstCountableTopology ι] (hτ : IsStoppingTime 𝓕 τ) (h : (range τ).Countable) :
    IsAccessibleTime 𝓕 τ := by
  have := h.to_subtype
  refine hτ.isAccessibleTime_of_stochGraph_subset_iUnion (ρ := fun (x : range τ) _ ↦ x)
    (fun x ↦ (IsPredictableTime.const 𝓕 x).isAccessibleTime) fun p hp ↦ ?_
  exact mem_iUnion.2 ⟨⟨τ p.2, mem_range_self p.2⟩, mem_stochGraph.2 (mem_stochGraph.1 hp)⟩

/-- On a countable time set, such as `ℕ`, every stopping time is accessible. -/
theorem IsStoppingTime.isAccessibleTime_of_countable [Countable ι] (hτ : IsStoppingTime 𝓕 τ) :
    IsAccessibleTime 𝓕 τ := by
  let _ := Preorder.topology ι
  have : OrderTopology ι := ⟨rfl⟩
  exact hτ.isAccessibleTime_of_countable_range (to_countable _)

end CountableRange

/-! ### Disjoint graphs and existence of the decomposition -/

section SecondCountable

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι m} {τ : Ω → WithTop ι} {P : Measure Ω}

/-- Countably many predictable times can be replaced by a sequence of predictable times with
pairwise disjoint graphs and the same union of graphs. -/
theorem exists_isPredictableTime_pairwise_disjoint_stochGraph [Countable κ]
    {σ : κ → Ω → WithTop ι} (hσ : ∀ k, IsPredictableTime 𝓕 (σ k)) :
    ∃ ρ : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (ρ n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (ρ n)) ∧
      ⋃ n, stochGraph (ρ n) = ⋃ k, stochGraph (σ k) := by
  refine exists_seq_pairwise_disjoint_stochGraph (.top 𝓕) (fun ρ hρ n ↦ ?_) hσ
  refine (hρ n).piecewise_top ?_
  simp only [ofPred_forall]
  exact .iInter fun k ↦ .iInter fun _ ↦ ((hρ k).measurableSet_leftMeasurableSpace_eq (ρ n)).compl

/-- The graph of an accessible time is covered by the pairwise disjoint graphs of a sequence of
predictable times. -/
theorem IsAccessibleTime.exists_pairwise_disjoint (hτ : IsAccessibleTime 𝓕 τ) :
    ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (σ n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (σ n)) ∧ stochGraph τ ⊆ ⋃ n, stochGraph (σ n) := by
  obtain ⟨ρ, hρ, hτρ⟩ := hτ.exists_stochGraph_subset_iUnion
  obtain ⟨σ, hσ, hσ_disj, hσρ⟩ := exists_isPredictableTime_pairwise_disjoint_stochGraph hρ
  exact ⟨σ, hσ, hσ_disj, hσρ ▸ hτρ⟩

open scoped Classical in
/-- **Decomposition of a stopping time** into an accessible part and a totally inaccessible part:
there is an event `A` known at `τ`, contained in `{τ < ∞}`, such that the restriction of `τ` to `A`
is accessible and its restriction to `Aᶜ` is totally inaccessible. Restrictions are equal to `⊤`
off the event. -/
theorem IsStoppingTime.exists_isAccessibleTime_isTotallyInaccessibleTime (P : Measure Ω)
    [SFinite P] (hτ : IsStoppingTime 𝓕 τ) :
    ∃ A, MeasurableSet[hτ.measurableSpace] A ∧ A ⊆ {ω | τ ω ≠ ⊤} ∧
      IsAccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤) ∧
      IsTotallyInaccessibleTime 𝓕 (Aᶜ.piecewise τ fun _ ↦ ⊤) P := by
  -- `s σ` is the event `{σ = τ < ∞}`, and `A` is the essential union of the events `s σ`.
  let s : {σ // IsPredictableTime 𝓕 σ} → Set Ω := fun σ ↦ {ω | σ.val ω = τ ω} ∩ {ω | τ ω ≠ ⊤}
  have hs (σ) : MeasurableSet[hτ.measurableSpace] (s σ) := by
    refine (hτ.leftMeasurableSpace_le _
      (σ.property.measurableSet_leftMeasurableSpace_eq τ)).inter ?_
    simpa only [lt_top_iff_ne_top] using hτ.measurableSet_lt_top
  obtain ⟨D, hD, hsD⟩ := P.exists_ae_subset_biUnion_countable_of_nullMeasurableSet s
    fun σ ↦ (hτ.measurableSpace_le _ (hs σ)).nullMeasurableSet
  have hA : MeasurableSet[hτ.measurableSpace] (⋃ σ ∈ D, s σ) := .biUnion hD fun σ _ ↦ hs σ
  refine ⟨⋃ σ ∈ D, s σ, hA, iUnion₂_subset fun σ _ ω hω ↦ hω.2, ?_,
    hτ.piecewise_top hA.compl, fun π hπ ↦ measure_mono_null (fun ω hω ↦ ?_)
      (ae_subset.1 (hsD ⟨π, hπ⟩))⟩
  · have := hD.to_subtype
    refine (hτ.piecewise_top hA).isAccessibleTime_of_stochGraph_subset_iUnion
      (ρ := fun σ : D ↦ σ.val.val) (fun σ ↦ σ.val.property.isAccessibleTime) ?_
    rw [stochGraph_piecewise_top]
    rintro p ⟨hp, -, hpA⟩
    obtain ⟨σ, hσ, hpσ⟩ := mem_iUnion₂.1 hpA
    exact mem_iUnion.2 ⟨⟨σ, hσ⟩, mem_stochGraph.2 ((mem_stochGraph.1 hp).trans hpσ.1.symm)⟩
  · obtain ⟨hπω, hω⟩ := hω
    by_cases h : ω ∈ ⋃ σ ∈ D, s σ
    · exact absurd (piecewise_eq_of_notMem _ _ _ (not_not_intro h)) hω
    · rw [piecewise_eq_of_mem _ _ _ (mem_compl h)] at hπω hω
      exact ⟨⟨hπω, hω⟩, h⟩

/-- Countably many stopping times can be replaced by a sequence of stopping times with pairwise
disjoint graphs and the same union of graphs, each of which is accessible or totally
inaccessible. -/
theorem Measure.exists_isAccessibleTime_or_isTotallyInaccessibleTime_iUnion_stochGraph_eq
    [Countable κ] (P : Measure Ω) [SFinite P] {T : κ → Ω → WithTop ι}
    (hT : ∀ k, IsStoppingTime 𝓕 (T k)) :
    ∃ S : ℕ → Ω → WithTop ι,
      (∀ n, IsAccessibleTime 𝓕 (S n) ∨ IsTotallyInaccessibleTime 𝓕 (S n) P) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (S n)) ∧
      ⋃ n, stochGraph (S n) = ⋃ k, stochGraph (T k) := by
  classical
  choose A _ _ hacc hinacc using
    fun k ↦ (hT k).exists_isAccessibleTime_isTotallyInaccessibleTime P
  -- Split each time, then make the graphs of all the parts disjoint.
  let U : κ ⊕ κ → Ω → WithTop ι :=
    Sum.elim (fun k ↦ (A k).piecewise (T k) fun _ ↦ ⊤) fun k ↦ (A k)ᶜ.piecewise (T k) fun _ ↦ ⊤
  have hU (i) : IsAccessibleTime 𝓕 (U i) ∨ IsTotallyInaccessibleTime 𝓕 (U i) P :=
    i.rec (fun k ↦ .inl (hacc k)) fun k ↦ .inr (hinacc k)
  have hrestrict (σ : ℕ → Ω → WithTop ι)
      (hσ : ∀ n, IsAccessibleTime 𝓕 (σ n) ∨ IsTotallyInaccessibleTime 𝓕 (σ n) P) (n : ℕ) :
      IsAccessibleTime 𝓕 ({ω | ∀ k < n, σ k ω ≠ σ n ω}.piecewise (σ n) fun _ ↦ ⊤) ∨
        IsTotallyInaccessibleTime 𝓕
          ({ω | ∀ k < n, σ k ω ≠ σ n ω}.piecewise (σ n) fun _ ↦ ⊤) P := by
    have hstop (k) : IsStoppingTime 𝓕 (σ k) :=
      (hσ k).elim IsAccessibleTime.isStoppingTime IsTotallyInaccessibleTime.isStoppingTime
    have hE : MeasurableSet[(hstop n).measurableSpace] {ω | ∀ k < n, σ k ω ≠ σ n ω} := by
      simp only [ofPred_forall, ne_comm (b := σ n _)]
      exact .iInter fun k ↦ .iInter fun _ ↦
        ((hstop n).measurableSet_eq_stopping_time (hstop k)).compl
    exact (hσ n).imp (·.piecewise_top hE) (·.piecewise_top hE)
  obtain ⟨S, hS, hS_disj, hSU⟩ := exists_seq_pairwise_disjoint_stochGraph
    (p := fun σ ↦ IsAccessibleTime 𝓕 σ ∨ IsTotallyInaccessibleTime 𝓕 σ P)
    (.inl (IsPredictableTime.top 𝓕).isAccessibleTime) hrestrict hU
  refine ⟨S, hS, hS_disj, hSU.trans ?_⟩
  rw [iUnion_sum, ← iUnion_union_distrib]
  refine iUnion_congr fun k ↦ ?_
  simp only [U, Sum.elim_inl, Sum.elim_inr, stochGraph_piecewise_top]
  rw [← inter_union_distrib_left, ← prod_union, union_compl_self, univ_prod_univ, inter_univ]

/-- For an s-finite measure, the graphs of countably many stopping times are covered by the graphs
of a sequence of predictable times and of a sequence of totally inaccessible times, all of them
pairwise disjoint. The graphs of the totally inaccessible times are contained in the union of the
given graphs. -/
theorem Measure.exists_isPredictableTime_isTotallyInaccessibleTime_iUnion_stochGraph_subset
    [Countable κ] (P : Measure Ω) [SFinite P] {T : κ → Ω → WithTop ι}
    (hT : ∀ k, IsStoppingTime 𝓕 (T k)) :
    ∃ S R : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (S n)) ∧
      (∀ n, IsTotallyInaccessibleTime 𝓕 (R n) P) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (S n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (R n)) ∧
      (∀ i j, Disjoint (stochGraph (S i)) (stochGraph (R j))) ∧
      ⋃ k, stochGraph (T k) ⊆ (⋃ n, stochGraph (S n)) ∪ ⋃ n, stochGraph (R n) ∧
      ⋃ n, stochGraph (R n) ⊆ ⋃ k, stochGraph (T k) := by
  classical
  obtain ⟨U, hU, hUd, hUT⟩ :=
    P.exists_isAccessibleTime_or_isTotallyInaccessibleTime_iUnion_stochGraph_eq hT
  have hU' (n : ℕ) : IsStoppingTime 𝓕 (U n) :=
    (hU n).elim IsAccessibleTime.isStoppingTime IsTotallyInaccessibleTime.isStoppingTime
  -- Cover the accessible times among the `U n` by disjoint graphs of predictable times `S i`.
  choose σ hσ hUσ using
    fun n : {n // IsAccessibleTime 𝓕 (U n)} ↦ n.property.exists_stochGraph_subset_iUnion
  obtain ⟨S, hS, hSd, hSσ⟩ := exists_isPredictableTime_pairwise_disjoint_stochGraph
    (σ := fun q : {n // IsAccessibleTime 𝓕 (U n)} × ℕ ↦ σ q.1 q.2) fun q ↦ hσ q.1 q.2
  -- Remove these graphs from the graphs of all the `U n`; nothing remains of the accessible ones.
  let R (n : ℕ) : Ω → WithTop ι := {ω | ∀ i, S i ω ≠ U n ω}.piecewise (U n) fun _ ↦ ⊤
  have hR (n : ℕ) : stochGraph (R n) = stochGraph (U n) \ ⋃ i, stochGraph (S i) := by
    rw [stochGraph_piecewise_top]
    ext p
    simp +contextual [eq_comm]
  have hRstop (n : ℕ) : IsStoppingTime 𝓕 (R n) := by
    refine (hU' n).piecewise_top ((hU' n).leftMeasurableSpace_le _ ?_)
    simp only [ofPred_forall]
    exact .iInter fun i ↦ ((hS i).measurableSet_leftMeasurableSpace_eq (U n)).compl
  refine ⟨S, R, hS, fun n ↦ ?_, hSd, ?_, fun i j ↦ ?_, ?_, ?_⟩
  · rcases hU n with hn | hn
    · refine (hRstop n).isTotallyInaccessibleTime_of_measure_ne_top_eq_zero ?_
      have hempty : stochGraph (R n) = ∅ := by
        rw [hR, sdiff_eq_empty, hSσ, iUnion_prod']
        exact (hUσ ⟨n, hn⟩).trans
          (subset_iUnion (fun k ↦ ⋃ j, stochGraph (σ k j)) ⟨n, hn⟩)
      simp [← snd_image_stochGraph, hempty]
    · exact hn.of_stochGraph_subset (hRstop n) ((hR n).trans_subset sdiff_subset)
  · exact hUd.mono fun i j h ↦ h.mono ((hR i).trans_subset sdiff_subset)
      ((hR j).trans_subset sdiff_subset)
  · rw [hR]
    exact disjoint_sdiff_right.mono_left (subset_iUnion (fun i ↦ stochGraph (S i)) i)
  · simp only [hR, ← hUT, ← iUnion_sdiff, union_sdiff_self]
    exact subset_union_right
  · simp only [hR, ← hUT]
    exact iUnion_mono fun n ↦ sdiff_subset

end SecondCountable

/-! ### A totally inaccessible time -/

section Atomless

variable [LinearOrder ι] [OrderBot ι]

/-- If the events known at time `t` do not split `{t < X}`, then up to the time `X` included, a
predictable set does not depend on the outcome. -/
private theorem prodMk_mem_iff_of_measurableSet_predictable {𝓕 : Filtration ι m} {X : Ω → ι}
    (h𝓕 : ∀ t, 𝓕 t ≤ m.collapse (X ⁻¹' Ioi t)) {B : Set (ι × Ω)}
    (hB : MeasurableSet[𝓕.predictable] B) {t : ι} {a b : Ω} (ha : ⊥ < X a) (hb : ⊥ < X b)
    (hta : t ≤ X a) (htb : t ≤ X b) : (t, a) ∈ B ↔ (t, b) ∈ B := by
  have key {s : ι} {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) (hsa : s < X a) (hsb : s < X b) :
      a ∈ A ↔ b ∈ A := by
    obtain h | h := (MeasurableSpace.measurableSet_collapse_iff.1 (h𝓕 s A hA)).2
    · exact iff_of_true (h hsa) (h hsb)
    · exact iff_of_false (disjoint_right.1 h hsa) (disjoint_right.1 h hsb)
  induction B, hB using MeasurableSpace.generateFrom_induction with
  | hC _ hs _ =>
    obtain ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩ := hs
    · simp [key hA ha hb]
    · simp only [mem_prod, mem_Ioi]
      exact and_congr_right fun hit ↦ key hA (hit.trans_le hta) (hit.trans_le htb)
  | empty => simp
  | compl _ _ ih => simp [ih]
  | iUnion _ _ ih => simp [ih]

/-- **A totally inaccessible time.** A random time `X` with an atomless law is totally inaccessible
for the filtration whose events at time `t` are the measurable sets which contain `{t < X}` or are
disjoint from it: as long as `X` has not occurred, nothing else is known. Since `X` is finite, it is
not accessible for this filtration unless `P = 0`. -/
theorem exists_isTotallyInaccessibleTime_coe [TopologicalSpace ι] [OrderClosedTopology ι]
    [MeasurableSpace ι] [OpensMeasurableSpace ι] {X : Ω → ι} (hX : Measurable X) (P : Measure Ω)
    [NullSingletonClass (P.map X)] :
    ∃ 𝓕 : Filtration ι m, (∀ t, 𝓕 t = m.collapse (X ⁻¹' Ioi t)) ∧
      IsTotallyInaccessibleTime 𝓕 (fun ω ↦ (X ω : WithTop ι)) P := by
  let 𝓕 : Filtration ι m :=
    { seq t := m.collapse (X ⁻¹' Ioi t)
      mono' _ _ hst := m.collapse_anti (preimage_mono (Ioi_subset_Ioi hst))
      le' _ := m.collapse_le _ }
  refine ⟨𝓕, fun _ ↦ rfl, fun t ↦ ?_, fun σ hσ ↦ ?_⟩
  · simp only [WithTop.coe_le_coe]
    refine MeasurableSpace.measurableSet_collapse_of_disjoint (hX measurableSet_Iic) ?_
    exact disjoint_left.2 fun ω hω hω' ↦ not_lt_of_ge hω hω'
  -- Where a predictable time equals `X`, the time `X` has at most one value other than `⊥`.
  have hsub : (X '' {ω | σ ω = X ω} \ {⊥}).Subsingleton := by
    have key {a b : Ω} (ha : σ a = X a) (ha' : X a ≠ ⊥) (hb : σ b = X b) (hb' : X b ≠ ⊥) :
        X b ≤ X a := by
      by_contra! hab
      have h := prodMk_mem_iff_of_measurableSet_predictable (𝓕 := 𝓕) (fun _ ↦ le_rfl)
        hσ.measurableSet_predictable_le ha'.bot_lt hb'.bot_lt le_rfl hab.le
      simp only [mem_ofPred_eq, ha, hb, le_refl, WithTop.coe_le_coe, true_iff] at h
      exact h.not_gt hab
    rintro _ ⟨⟨a, ha, rfl⟩, ha'⟩ _ ⟨⟨b, hb, rfl⟩, hb'⟩
    exact (key hb hb' ha ha').antisymm (key ha ha' hb hb')
  have hnull : P.map X ({⊥} ∪ X '' {ω | σ ω = X ω} \ {⊥}) = 0 :=
    measure_union_null (measure_singleton ⊥) (hsub.measure_zero _)
  refine measure_mono_null (fun ω hω ↦ ?_)
    (Measure.preimage_null_of_map_null hX.aemeasurable hnull)
  rw [union_sdiff_self]
  exact .inr (mem_image_of_mem X hω.1)

end Atomless

end MeasureTheory
