/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Time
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
* `MeasureTheory.exists_isAccessibleTime_or_isTotallyInaccessibleTime_iUnion_stochGraph_eq`:
  countably many stopping times can be replaced by stopping times with pairwise disjoint graphs and
  the same union of graphs, each of them accessible or totally inaccessible.

A stopping time with countably many values is accessible, so on a countable time set, such as `ℕ`,
all stopping times are (`MeasureTheory.IsStoppingTime.isAccessibleTime_of_countable`). In contrast,
a random time with an atomless law is totally inaccessible if nothing but the time itself is
observed (`MeasureTheory.exists_isTotallyInaccessibleTime_coe`).

No completeness or right continuity of the filtration is assumed.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter IV, §3.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, Section 7.3.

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
  -- The infinite time is added to the family since `κ` may be empty.
  let π : Option (κ × ℕ) → Ω → WithTop ι := fun o ↦ o.elim (fun _ ↦ ⊤) fun q ↦ σ q.1 q.2
  have hπ (o) : IsPredictableTime 𝓕 (π o) := by
    cases o with
    | none => exact .top 𝓕
    | some q => exact hσ q.1 q.2
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option (κ × ℕ))
  refine ⟨hτ, fun n ↦ π (f n), fun n ↦ hπ _, h.trans (iUnion_subset fun k ↦ (hρσ k).trans ?_)⟩
  rw [hf.iUnion_comp fun o ↦ stochGraph (π o)]
  exact iUnion_subset fun n ↦ subset_iUnion (fun o ↦ stochGraph (π o)) (some (k, n))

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

/-- Let `p` be a property of random times which holds for the infinite time and is preserved when
each time of a sequence is restricted to the event that it differs from the previous ones. Then
countably many times with the property `p` can be replaced by a sequence of times with the property
`p`, with pairwise disjoint graphs and the same union of graphs. -/
private theorem exists_seq_pairwise_disjoint_stochGraph [LinearOrder ι] [Countable κ]
    {p : (Ω → WithTop ι) → Prop} (htop : p fun _ ↦ ⊤)
    (hp : ∀ σ : ℕ → Ω → WithTop ι, (∀ n, p (σ n)) →
      ∀ n, p ({ω | ∀ k < n, σ k ω ≠ σ n ω}.piecewise (σ n) fun _ ↦ ⊤))
    {T : κ → Ω → WithTop ι} (hT : ∀ k, p (T k)) :
    ∃ S : ℕ → Ω → WithTop ι, (∀ n, p (S n)) ∧ Pairwise (Disjoint on fun n ↦ stochGraph (S n)) ∧
      ⋃ n, stochGraph (S n) = ⋃ k, stochGraph (T k) := by
  -- The infinite time is added to the family since `κ` may be empty.
  let U : Option κ → Ω → WithTop ι := fun o ↦ o.elim (fun _ ↦ ⊤) T
  have hU (o) : p (U o) := by
    cases o with
    | none => exact htop
    | some k => exact hT k
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option κ)
  refine ⟨_, hp (fun n ↦ U (f n)) fun n ↦ hU _, ?_, ?_⟩
  · simp only [stochGraph_piecewise_top_eq_disjointed fun n ↦ U (f n)]
    exact disjoint_disjointed _
  · simp only [stochGraph_piecewise_top_eq_disjointed fun n ↦ U (f n), iUnion_disjointed]
    rw [hf.iUnion_comp fun o ↦ stochGraph (U o), iUnion_option]
    simp [U]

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
theorem exists_isAccessibleTime_or_isTotallyInaccessibleTime_iUnion_stochGraph_eq [Countable κ]
    (P : Measure Ω) [SFinite P] {T : κ → Ω → WithTop ι} (hT : ∀ k, IsStoppingTime 𝓕 (T k)) :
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

end SecondCountable

/-! ### A totally inaccessible time -/

section Atomless

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderClosedTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι]

/-- The filtration on `ι` generated by the identity, seen as a random time: at time `t` one knows
whether each time `s ≤ t` has passed. -/
private def identityFiltration (ι : Type*) [LinearOrder ι] [TopologicalSpace ι]
    [OrderClosedTopology ι] [mι : MeasurableSpace ι] [OpensMeasurableSpace ι] :
    Filtration ι mι where
  seq t := MeasurableSpace.generateFrom (Iic '' Iic t)
  mono' _ _ hst := MeasurableSpace.generateFrom_mono (image_mono (Iic_subset_Iic.2 hst))
  le' _ := MeasurableSpace.generateFrom_le (forall_mem_image.2 fun _ _ ↦ measurableSet_Iic)

omit [OrderBot ι] in
/-- Before the time occurs, the information available at time `t` does not depend on its value. -/
private theorem mem_iff_mem_of_measurableSet_identityFiltration {t a b : ι} {A : Set ι}
    (hA : MeasurableSet[identityFiltration ι t] A) (ha : t < a) (hb : t < b) :
    a ∈ A ↔ b ∈ A := by
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC _ hs _ =>
    obtain ⟨s, hs, rfl⟩ := hs
    simp [(hs.trans_lt ha).not_ge, (hs.trans_lt hb).not_ge]
  | empty => simp
  | compl _ _ ih => simp [ih]
  | iUnion _ _ ih => simp [ih]

/-- Up to the time included, a predictable set does not depend on the value of the time. -/
private theorem prodMk_mem_iff_of_measurableSet_predictable_identityFiltration {t a b : ι}
    {B : Set (ι × ι)} (hB : MeasurableSet[(identityFiltration ι).predictable] B)
    (ha : ⊥ < a) (hb : ⊥ < b) (hta : t ≤ a) (htb : t ≤ b) : (t, a) ∈ B ↔ (t, b) ∈ B := by
  induction B, hB using MeasurableSpace.generateFrom_induction with
  | hC _ hs _ =>
    obtain ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩ := hs
    · simp [mem_iff_mem_of_measurableSet_identityFiltration hA ha hb]
    · simp only [mem_prod, mem_Ioi]
      exact and_congr_right fun hit ↦ mem_iff_mem_of_measurableSet_identityFiltration hA
        (hit.trans_le hta) (hit.trans_le htb)
  | empty => simp
  | compl _ _ ih => simp [ih]
  | iUnion _ _ ih => simp [ih]

/-- **A totally inaccessible time.** A random time with an atomless law `P` is totally inaccessible
for some filtration, for instance the one for which nothing but the time itself is observed. The
time is realized as the identity on the time set `ι`, with law `P`. Since it is finite, it is not
accessible for this filtration unless `P = 0`. -/
theorem exists_isTotallyInaccessibleTime_coe (P : Measure ι) [NullSingletonClass P] :
    ∃ 𝓕 : Filtration ι ‹MeasurableSpace ι›,
      IsTotallyInaccessibleTime 𝓕 (fun t : ι ↦ (t : WithTop ι)) P := by
  refine ⟨identityFiltration ι, fun t ↦ ?_, fun σ hσ ↦ ?_⟩
  · simp only [WithTop.coe_le_coe]
    exact MeasurableSpace.measurableSet_generateFrom ⟨t, self_mem_Iic, rfl⟩
  -- A predictable time equals the identity for at most one value other than `⊥`.
  have hsub : ({t | σ t = t} \ {⊥}).Subsingleton := by
    have key {a b : ι} (ha : σ a = a) (ha' : a ≠ ⊥) (hb : σ b = b) (hb' : b ≠ ⊥) : b ≤ a := by
      by_contra! hab
      have h := prodMk_mem_iff_of_measurableSet_predictable_identityFiltration
        hσ.measurableSet_predictable_le ha'.bot_lt hb'.bot_lt le_rfl hab.le
      simp only [mem_ofPred_eq, ha, hb, le_refl, WithTop.coe_le_coe, true_iff] at h
      exact h.not_gt hab
    exact fun a ha b hb ↦ (key hb.1 hb.2 ha.1 ha.2).antisymm (key ha.1 ha.2 hb.1 hb.2)
  refine measure_mono_null (t := {⊥} ∪ {t | σ t = t} \ {⊥}) (fun t ht ↦ ?_)
    (measure_union_null (measure_singleton ⊥) (hsub.measure_zero P))
  by_cases h : t = ⊥
  · exact .inl h
  · exact .inr ⟨ht.1, h⟩

end Atomless

end MeasureTheory
