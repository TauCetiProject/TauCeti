/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Time
import TauCeti.MeasureTheory.MeasurableSpace.Collapse
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Process.Stopping

/-!
# Accessible and totally inaccessible times

A stopping time is accessible (`MeasureTheory.IsAccessibleTime`) if its graph is covered by the
graphs of countably many predictable times, and totally inaccessible
(`MeasureTheory.IsTotallyInaccessibleTime`) if it almost surely differs, where it is finite, from
every predictable time. Every stopping time `τ` splits into an accessible part `τ_A` and a totally
inaccessible part `τ_{Aᶜ}`, where `τ_A` is equal to `τ` on `A` and to `⊤` elsewhere, and the event
`A` is unique up to a null set on `{τ < ⊤}`. The splitting separates the jumps of a process which
can be handled at predictable times, by conditioning on the strict past, from those which no
predictable time meets.

The two notions make sense for every filtration on a preordered time set with a least element. The
existence of the decomposition assumes that the time set is linearly ordered with a second-countable
order topology and that the measure is s-finite. In discrete time all stopping times are accessible:
the graph of a stopping time with countable range is covered by the graphs of constant times. In the
other direction, any random time whose law does not charge the points of the time set is totally
inaccessible for a suitable filtration.

## Main definitions and results

* `MeasureTheory.IsAccessibleTime`, `MeasureTheory.IsTotallyInaccessibleTime`.
* `MeasureTheory.exists_isPredictableTime_pairwise_disjoint_stochGraph`: countably many predictable
  times can be replaced by predictable times with pairwise disjoint graphs and the same union of
  graphs. `MeasureTheory.exists_isStoppingTime_pairwise_disjoint_stochGraph` is the version for
  stopping times.
* `MeasureTheory.IsStoppingTime.exists_isAccessibleTime_isTotallyInaccessibleTime`: the
  decomposition of a stopping time.
* `MeasureTheory.measure_symmDiff_inter_eq_zero_of_isAccessibleTime`: its uniqueness.
* `MeasureTheory.exists_isAccessibleTime_or_isTotallyInaccessibleTime_pairwise_disjoint`: a
  countable union of graphs of stopping times is the disjoint union of the graphs of countably many
  stopping times, each accessible or totally inaccessible.
* `MeasureTheory.IsStoppingTime.isTotallyInaccessibleTime_of_forall_subset_or_disjoint`: a time
  whose law does not charge points is totally inaccessible if, before it occurs, the filtration
  carries no information.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter IV, §3.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, Section 7.3.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/AccessibleTime.lean` by Rémy Degenne, for the disjoint covers, the
intersections of graphs and the uniqueness of the decomposition. The two definitions follow file
`BrownianMotion/StochasticIntegral/PredictableTime.lean` by Etienne Marion; no code of that file
was copied.
-/

public section

open Function Set
open scoped symmDiff

namespace MeasureTheory

variable {ι Ω κ : Type*} {mΩ : MeasurableSpace Ω} {σ τ : Ω → WithTop ι} {A B : Set Ω}
  {P : Measure Ω}

/-- Countably many random times with a property shared by the infinite time can be listed as a
sequence of times with this property, without changing the union of the graphs. -/
private theorem exists_seq_iUnion_stochGraph_eq [Countable κ] {p : (Ω → WithTop ι) → Prop}
    (htop : p fun _ ↦ ⊤) {σ : κ → Ω → WithTop ι} (hσ : ∀ k, p (σ k)) :
    ∃ σ' : ℕ → Ω → WithTop ι, (∀ n, p (σ' n)) ∧
      ⋃ n, stochGraph (σ' n) = ⋃ k, stochGraph (σ k) := by
  obtain ⟨σ', h⟩ := ((countable_range σ).insert fun _ ↦ ⊤).exists_eq_range (insert_nonempty _ _)
  refine ⟨σ', fun n ↦ ?_, ?_⟩
  · obtain h' | ⟨k, h'⟩ : σ' n ∈ insert (fun _ ↦ ⊤) (range σ) := h ▸ mem_range_self n
    · exact h' ▸ htop
    · exact h' ▸ hσ k
  · rw [← biUnion_range (g := stochGraph), ← h, biUnion_insert, stochGraph_top, empty_union,
      biUnion_range]

/-- Countably many random times with a property `p` can be replaced by a sequence of times with this
property which have pairwise disjoint graphs and the same union of graphs, if `p` is preserved by
restricting a time to the event where it differs from finitely many others. -/
private theorem exists_seq_pairwise_disjoint_stochGraph [Countable κ]
    {p : (Ω → WithTop ι) → Prop} (htop : p fun _ ↦ ⊤)
    (hp : ∀ σ : ℕ → Ω → WithTop ι, (∀ n, p (σ n)) → ∀ (n : ℕ)
      [DecidablePred (· ∈ {ω | ∀ m < n, σ m ω ≠ σ n ω})],
      p ({ω | ∀ m < n, σ m ω ≠ σ n ω}.piecewise (σ n) fun _ ↦ ⊤))
    {σ : κ → Ω → WithTop ι} (hσ : ∀ k, p (σ k)) :
    ∃ σ' : ℕ → Ω → WithTop ι, (∀ n, p (σ' n)) ∧ Pairwise (Disjoint on fun n ↦ stochGraph (σ' n)) ∧
      ⋃ n, stochGraph (σ' n) = ⋃ k, stochGraph (σ k) := by
  classical
  obtain ⟨ρ, hρ, hρσ⟩ := exists_seq_iUnion_stochGraph_eq htop hσ
  refine ⟨_, fun n ↦ hp ρ hρ n, ?_, ?_⟩
  · simp only [stochGraph_piecewise_ne_top_eq_disjointed]
    exact disjoint_disjointed _
  · simp only [stochGraph_piecewise_ne_top_eq_disjointed]
    rw [iUnion_disjointed, hρσ]

section Preorder

variable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

/-- A stopping time is accessible if its graph is covered by the graphs of countably many
predictable times. -/
structure IsAccessibleTime (𝓕 : Filtration ι mΩ) (τ : Ω → WithTop ι) : Prop where
  /-- An accessible time is a stopping time. -/
  isStoppingTime : IsStoppingTime 𝓕 τ
  /-- The graph of an accessible time is covered by the graphs of countably many predictable
  times. -/
  exists_stochGraph_subset : ∃ σ : ℕ → Ω → WithTop ι,
    (∀ n, IsPredictableTime 𝓕 (σ n)) ∧ stochGraph τ ⊆ ⋃ n, stochGraph (σ n)

/-- A stopping time `τ` is totally inaccessible if `P {τ = σ < ⊤} = 0` for every predictable
time `σ`. -/
structure IsTotallyInaccessibleTime (𝓕 : Filtration ι mΩ) (τ : Ω → WithTop ι) (P : Measure Ω) :
    Prop where
  /-- A totally inaccessible time is a stopping time. -/
  isStoppingTime : IsStoppingTime 𝓕 τ
  /-- A totally inaccessible time almost surely differs from every predictable time where that time
  is finite. -/
  measure_eq_lt_top_eq_zero : ∀ σ, IsPredictableTime 𝓕 σ → P {ω | τ ω = σ ω ∧ σ ω < ⊤} = 0

/-! ### Accessible times -/

/-- A predictable time is accessible. -/
theorem IsPredictableTime.isAccessibleTime (hτ : IsPredictableTime 𝓕 τ) : IsAccessibleTime 𝓕 τ :=
  ⟨hτ.isStoppingTime, fun _ ↦ τ, fun _ ↦ hτ, (iUnion_const _).ge⟩

/-- A stopping time whose graph is covered by the graphs of countably many accessible times is
accessible. -/
theorem IsStoppingTime.isAccessibleTime_of_subset_iUnion [Countable κ] (hτ : IsStoppingTime 𝓕 τ)
    {σ : κ → Ω → WithTop ι} (hσ : ∀ k, IsAccessibleTime 𝓕 (σ k))
    (h : stochGraph τ ⊆ ⋃ k, stochGraph (σ k)) : IsAccessibleTime 𝓕 τ := by
  choose ρ hρ hσρ using fun k ↦ (hσ k).exists_stochGraph_subset
  obtain ⟨ρ', hρ', hρρ'⟩ := exists_seq_iUnion_stochGraph_eq (IsPredictableTime.top 𝓕)
    (σ := fun q : κ × ℕ ↦ ρ q.1 q.2) fun q ↦ hρ q.1 q.2
  refine ⟨hτ, ρ', hρ', h.trans ?_⟩
  rw [hρρ', iUnion_prod']
  exact iUnion_mono hσρ

/-- A stopping time whose graph is contained in the graph of an accessible time is accessible. -/
theorem IsAccessibleTime.of_stochGraph_subset (hτ : IsAccessibleTime 𝓕 τ)
    (hσ : IsStoppingTime 𝓕 σ) (h : stochGraph σ ⊆ stochGraph τ) : IsAccessibleTime 𝓕 σ :=
  ⟨hσ, hτ.exists_stochGraph_subset.imp fun _ hρ ↦ ⟨hρ.1, h.trans hρ.2⟩⟩

/-- The restriction of an accessible time `τ` to an event known at `τ` is accessible. -/
theorem IsAccessibleTime.piecewise_top [DecidablePred (· ∈ A)] (hτ : IsAccessibleTime 𝓕 τ)
    (hA : MeasurableSet[hτ.isStoppingTime.measurableSpace] A) :
    IsAccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤) :=
  hτ.of_stochGraph_subset (hτ.isStoppingTime.piecewise_top hA)
    (stochGraph_piecewise_top τ A ▸ inter_subset_left)

/-! ### Totally inaccessible times -/

/-- An almost surely infinite stopping time is totally inaccessible. -/
theorem IsStoppingTime.isTotallyInaccessibleTime_of_ae_eq_top (hτ : IsStoppingTime 𝓕 τ)
    (h : ∀ᵐ ω ∂P, τ ω = ⊤) : IsTotallyInaccessibleTime 𝓕 τ P :=
  ⟨hτ, fun _ _ ↦ measure_mono_null (fun _ hω ↦ (hω.1.trans_lt hω.2).ne) h⟩

namespace IsTotallyInaccessibleTime

/-- The graph of a totally inaccessible time meets the graph of a predictable time in an evanescent
set. -/
theorem measure_snd_image_inter_stochGraph_eq_zero (hτ : IsTotallyInaccessibleTime 𝓕 τ P)
    (hσ : IsPredictableTime 𝓕 σ) : P (Prod.snd '' (stochGraph τ ∩ stochGraph σ)) = 0 := by
  simpa only [snd_image_stochGraph_inter_stochGraph, WithTop.lt_top_iff_ne_top] using
    hτ.measure_eq_lt_top_eq_zero σ hσ

/-- The graph of a totally inaccessible time meets the graph of an accessible time in an evanescent
set. -/
theorem measure_snd_image_inter_eq_zero (hτ : IsTotallyInaccessibleTime 𝓕 τ P)
    (hσ : IsAccessibleTime 𝓕 σ) : P (Prod.snd '' (stochGraph τ ∩ stochGraph σ)) = 0 := by
  obtain ⟨ρ, hρ, hσρ⟩ := hσ.exists_stochGraph_subset
  refine measure_mono_null (image_mono (inter_subset_inter_right _ hσρ)) ?_
  rw [inter_iUnion, image_iUnion]
  exact measure_iUnion_null fun n ↦ hτ.measure_snd_image_inter_stochGraph_eq_zero (hρ n)

/-- A stopping time which is both accessible and totally inaccessible is almost surely infinite. -/
theorem measure_ne_top_eq_zero_of_isAccessibleTime (hτ : IsTotallyInaccessibleTime 𝓕 τ P)
    (hτ' : IsAccessibleTime 𝓕 τ) : P {ω | τ ω ≠ ⊤} = 0 := by
  simpa only [inter_self, snd_image_stochGraph] using hτ.measure_snd_image_inter_eq_zero hτ'

/-- A stopping time whose graph is contained in the graph of a totally inaccessible time is totally
inaccessible. -/
theorem of_stochGraph_subset (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hσ : IsStoppingTime 𝓕 σ)
    (h : stochGraph σ ⊆ stochGraph τ) : IsTotallyInaccessibleTime 𝓕 σ P := by
  refine ⟨hσ, fun ρ hρ ↦ ?_⟩
  simp only [WithTop.lt_top_iff_ne_top, ← snd_image_stochGraph_inter_stochGraph]
  exact measure_mono_null (image_mono (inter_subset_inter_left _ h))
    (hτ.measure_snd_image_inter_stochGraph_eq_zero hρ)

/-- The restriction of a totally inaccessible time `τ` to an event known at `τ` is totally
inaccessible. -/
theorem piecewise_top [DecidablePred (· ∈ A)] (hτ : IsTotallyInaccessibleTime 𝓕 τ P)
    (hA : MeasurableSet[hτ.isStoppingTime.measurableSpace] A) :
    IsTotallyInaccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤) P :=
  hτ.of_stochGraph_subset (hτ.isStoppingTime.piecewise_top hA)
    (stochGraph_piecewise_top τ A ▸ inter_subset_left)

end IsTotallyInaccessibleTime

open scoped Classical in
/-- **Uniqueness of the decomposition** of a stopping time into an accessible part and a totally
inaccessible part: if `τ_A` and `τ_B` are accessible and `τ_{Aᶜ}` and `τ_{Bᶜ}` are totally
inaccessible, then `A` and `B` coincide almost surely on `{τ < ⊤}`. Here `τ_A` is equal to `τ` on
`A` and to `⊤` elsewhere. -/
theorem measure_symmDiff_inter_eq_zero_of_isAccessibleTime
    (hA : IsAccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤))
    (hAc : IsTotallyInaccessibleTime 𝓕 (Aᶜ.piecewise τ fun _ ↦ ⊤) P)
    (hB : IsAccessibleTime 𝓕 (B.piecewise τ fun _ ↦ ⊤))
    (hBc : IsTotallyInaccessibleTime 𝓕 (Bᶜ.piecewise τ fun _ ↦ ⊤) P) :
    P ((A ∆ B) ∩ {ω | τ ω ≠ ⊤}) = 0 := by
  -- Over `A \ B`, the graphs of `τ_A` and of `τ_{Bᶜ}` both coincide with the graph of `τ`.
  have h (A B : Set Ω) : (A \ B) ∩ {ω | τ ω ≠ ⊤} ⊆
      Prod.snd '' (stochGraph (Bᶜ.piecewise τ fun _ ↦ ⊤) ∩
        stochGraph (A.piecewise τ fun _ ↦ ⊤)) := by
    rintro ω ⟨⟨hωA, hωB⟩, hω⟩
    simpa [snd_image_stochGraph_inter_stochGraph, hωA, hωB] using hω
  rw [symmDiff_def, union_inter_distrib_right]
  exact measure_union_null
    (measure_mono_null (h A B) (hBc.measure_snd_image_inter_eq_zero hA))
    (measure_mono_null (h B A) (hAc.measure_snd_image_inter_eq_zero hB))

end Preorder

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

/-! ### Times with a diffuse law which come without warning -/

/-- Suppose that before the stopping time `τ` occurs, the filtration carries no information: every
event known at time `s` contains `{s < τ}` or is disjoint from it. If moreover `P {τ = t} = 0` for
every time `t`, then `τ` is totally inaccessible. -/
theorem IsStoppingTime.isTotallyInaccessibleTime_of_forall_subset_or_disjoint
    (hτ : IsStoppingTime 𝓕 τ)
    (h𝓕 : ∀ (s : ι) (A : Set Ω), MeasurableSet[𝓕 s] A →
      {ω | s < τ ω} ⊆ A ∨ Disjoint A {ω | s < τ ω})
    (hP : ∀ t : ι, P {ω | τ ω = t} = 0) : IsTotallyInaccessibleTime 𝓕 τ P := by
  -- On `S = {(t, ω) | ⊥ < τ ω, t ≤ τ ω}`, a predictable set is a deterministic set of times.
  let S : Set (ι × Ω) := {p | ((⊥ : ι) : WithTop ι) < τ p.2 ∧ (p.1 : WithTop ι) ≤ τ p.2}
  have hle : 𝓕.predictable ≤
      ((⊤ : MeasurableSpace ι).comap (Prod.fst ∘ ((↑) : S → ι × Ω))).map (↑) := by
    refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun s A hA ↦ ?_)
    · rcases h𝓕 ⊥ A hA with h | h
      · exact ⟨{⊥}, trivial, by ext ⟨p, hp⟩; simpa using fun _ ↦ h hp.1⟩
      · exact ⟨∅, trivial, by ext ⟨p, hp⟩; simpa using fun _ ↦ disjoint_right.1 h hp.1⟩
    · have hs {p : ι × Ω} (hp : p ∈ S) (h : s < p.1) : (s : WithTop ι) < τ p.2 :=
        (WithTop.coe_lt_coe.2 h).trans_le hp.2
      rcases h𝓕 s A hA with h | h
      · exact ⟨Ioi s, trivial, by ext ⟨p, hp⟩; simpa using fun h' ↦ h (hs hp h')⟩
      · exact ⟨∅, trivial, by ext ⟨p, hp⟩; simpa using fun h' ↦ disjoint_right.1 h (hs hp h')⟩
  refine ⟨hτ, fun σ hσ ↦ ?_⟩
  obtain ⟨D, -, hD⟩ := hle _ hσ.measurableSet_predictable_le
  have hD {t : ι} {ω : Ω} (hω : ((⊥ : ι) : WithTop ι) < τ ω) (ht : (t : WithTop ι) ≤ τ ω) :
      t ∈ D ↔ σ ω ≤ t := Set.ext_iff.1 hD ⟨(t, ω), hω, ht⟩
  -- Where `⊥ < τ = σ < ⊤`, the value of `τ` is the least element of `D`.
  have hleast {ω : Ω} (hbot : τ ω ≠ (⊥ : ι)) (hω : τ ω = σ ω ∧ σ ω < ⊤) :
      ∃ t : ι, τ ω = t ∧ IsLeast D t := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω.2.ne
    have hτt : τ ω = t := hω.1.trans ht.symm
    have hbot : ((⊥ : ι) : WithTop ι) < τ ω := lt_of_le_of_ne (by simp) hbot.symm
    refine ⟨t, hτt, (hD hbot hτt.ge).2 ht.ge, fun s hs ↦ ?_⟩
    by_contra! hst
    have hst' : (s : WithTop ι) < t := WithTop.coe_lt_coe.2 hst
    exact (((hD hbot (hτt ▸ hst'.le)).1 hs).trans_lt hst').ne ht.symm
  -- Hence `{τ = σ < ⊤}` is contained in the union of `{τ = ⊥}` and of at most one event `{τ = t}`.
  have hne (t : ι) : ∀ᵐ ω ∂P, τ ω ≠ t := measure_eq_zero_iff_ae_notMem.1 (hP t)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  by_cases hDt : ∃ t, IsLeast D t
  · obtain ⟨t, ht⟩ := hDt
    filter_upwards [hne ⊥, hne t] with ω hbot hωt hω
    obtain ⟨s, hs, hsD⟩ := hleast hbot hω
    exact hωt (hsD.unique ht ▸ hs)
  · filter_upwards [hne ⊥] with ω hbot hω
    exact hDt ((hleast hbot hω).imp fun _ h ↦ h.2)

/-- A random time whose law does not charge the points of the time set is totally inaccessible for
some filtration, namely the one whose events at time `t` are the measurable sets which contain
`{t < τ}` or are disjoint from it. -/
theorem exists_filtration_isTotallyInaccessibleTime
    (hτ : ∀ t : ι, MeasurableSet {ω | τ ω ≤ t}) (hP : ∀ t : ι, P {ω | τ ω = t} = 0) :
    ∃ 𝓕 : Filtration ι mΩ, IsTotallyInaccessibleTime 𝓕 τ P := by
  let 𝓕 : Filtration ι mΩ :=
    { seq t := mΩ.collapse {ω | t < τ ω}
      mono' _ _ hst := MeasurableSpace.collapse_anti _ fun _ hω ↦
        (WithTop.coe_le_coe.2 hst).trans_lt hω
      le' _ := MeasurableSpace.collapse_le _ _ }
  refine ⟨𝓕, IsStoppingTime.isTotallyInaccessibleTime_of_forall_subset_or_disjoint
    (fun t ↦ ?_) (fun s A hA ↦ ?_) hP⟩
  · exact MeasurableSpace.measurableSet_collapse_iff.2
      ⟨hτ t, .inr <| disjoint_left.2 fun ω (h : τ ω ≤ t) (h' : t < τ ω) ↦ h.not_gt h'⟩
  · exact (MeasurableSpace.measurableSet_collapse_iff.1 hA).2

variable [TopologicalSpace ι] [OrderTopology ι]

/-! ### Times with countable range -/

/-- A stopping time with countable range is accessible. In particular, all stopping times are
accessible if the time set is countable, as `ℕ` is. -/
theorem IsStoppingTime.isAccessibleTime_of_countable_range [FirstCountableTopology ι]
    (hτ : IsStoppingTime 𝓕 τ) (h : (range τ).Countable) : IsAccessibleTime 𝓕 τ := by
  have := h.to_subtype
  exact hτ.isAccessibleTime_of_subset_iUnion
    (fun t : range τ ↦ (IsPredictableTime.const 𝓕 (t : WithTop ι)).isAccessibleTime)
    fun p hp ↦ mem_iUnion.2 ⟨⟨τ p.2, mem_range_self _⟩, mem_stochGraph.2 (mem_stochGraph.1 hp)⟩

/-- A random time with countable range is totally inaccessible if and only if it is an almost surely
infinite stopping time. In particular, there are no other totally inaccessible times on `ℕ`. -/
theorem isTotallyInaccessibleTime_iff_of_countable_range [FirstCountableTopology ι]
    (h : (range τ).Countable) :
    IsTotallyInaccessibleTime 𝓕 τ P ↔ IsStoppingTime 𝓕 τ ∧ ∀ᵐ ω ∂P, τ ω = ⊤ :=
  ⟨fun hτ ↦ ⟨hτ.isStoppingTime, hτ.measure_ne_top_eq_zero_of_isAccessibleTime
    (hτ.isStoppingTime.isAccessibleTime_of_countable_range h)⟩,
    fun hτ ↦ hτ.1.isTotallyInaccessibleTime_of_ae_eq_top hτ.2⟩

/-! ### Disjoint graphs -/

variable [SecondCountableTopology ι]

/-- Countably many predictable times can be replaced by a sequence of predictable times with
pairwise disjoint graphs and the same union of graphs. -/
theorem exists_isPredictableTime_pairwise_disjoint_stochGraph [Countable κ]
    {σ : κ → Ω → WithTop ι} (hσ : ∀ k, IsPredictableTime 𝓕 (σ k)) :
    ∃ σ' : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (σ' n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (σ' n)) ∧
      ⋃ n, stochGraph (σ' n) = ⋃ k, stochGraph (σ k) := by
  refine exists_seq_pairwise_disjoint_stochGraph (IsPredictableTime.top 𝓕)
    (fun σ hσ n _ ↦ (hσ n).piecewise_top ?_) hσ
  simp only [ofPred_forall]
  exact .biInter (to_countable (Iio n)) fun m _ ↦
    ((hσ m).measurableSet_leftMeasurableSpace_eq (σ n)).compl

omit [OrderBot ι] in
/-- Countably many stopping times can be replaced by a sequence of stopping times with pairwise
disjoint graphs and the same union of graphs. -/
theorem exists_isStoppingTime_pairwise_disjoint_stochGraph [Countable κ]
    {σ : κ → Ω → WithTop ι} (hσ : ∀ k, IsStoppingTime 𝓕 (σ k)) :
    ∃ σ' : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime 𝓕 (σ' n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (σ' n)) ∧
      ⋃ n, stochGraph (σ' n) = ⋃ k, stochGraph (σ k) := by
  refine exists_seq_pairwise_disjoint_stochGraph (isStoppingTime_top 𝓕)
    (fun σ hσ n _ ↦ (hσ n).piecewise_top ?_) hσ
  simp only [ofPred_forall, ne_comm (b := σ n _)]
  exact .biInter (to_countable (Iio n)) fun m _ ↦
    ((hσ n).measurableSet_eq_stopping_time (hσ m)).compl

/-- The graph of an accessible time is covered by the pairwise disjoint graphs of a sequence of
predictable times. -/
theorem IsAccessibleTime.exists_pairwise_disjoint (hτ : IsAccessibleTime 𝓕 τ) :
    ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (σ n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (σ n)) ∧ stochGraph τ ⊆ ⋃ n, stochGraph (σ n) := by
  obtain ⟨ρ, hρ, hτρ⟩ := hτ.exists_stochGraph_subset
  obtain ⟨σ, hσ, hdisj, hσρ⟩ := exists_isPredictableTime_pairwise_disjoint_stochGraph hρ
  exact ⟨σ, hσ, hdisj, hσρ ▸ hτρ⟩

/-! ### The decomposition of a stopping time -/

open scoped Classical in
/-- **Decomposition of a stopping time** into an accessible part and a totally inaccessible part:
for every stopping time `τ` there is an event `A ⊆ {τ < ⊤}`, known at `τ`, such that the restriction
of `τ` to `A` is accessible and its restriction to `Aᶜ` is totally inaccessible. -/
theorem IsStoppingTime.exists_isAccessibleTime_isTotallyInaccessibleTime [SFinite P]
    (hτ : IsStoppingTime 𝓕 τ) :
    ∃ A, MeasurableSet[hτ.measurableSpace] A ∧ A ⊆ {ω | τ ω < ⊤} ∧
      IsAccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤) ∧
      IsTotallyInaccessibleTime 𝓕 (Aᶜ.piecewise τ fun _ ↦ ⊤) P := by
  let E (σ : {σ // IsPredictableTime 𝓕 σ}) : Set Ω := {ω | τ ω = σ.val ω ∧ τ ω < ⊤}
  have hE (σ) : MeasurableSet[hτ.measurableSpace] (E σ) :=
    (hτ.measurableSet_eq_stopping_time σ.property.isStoppingTime).inter hτ.measurableSet_lt_top
  -- Countably many of the events `{τ = σ < ⊤}` cover all of them up to null sets.
  obtain ⟨C, hC, hCE⟩ := P.exists_ae_subset_biUnion_countable_of_nullMeasurableSet E
    fun σ ↦ (hτ.measurableSpace_le _ (hE σ)).nullMeasurableSet
  have hA : MeasurableSet[hτ.measurableSpace] (⋃ σ ∈ C, E σ) := .biUnion hC fun σ _ ↦ hE σ
  refine ⟨⋃ σ ∈ C, E σ, hA, iUnion₂_subset fun σ _ ω hω ↦ hω.2, ?_, hτ.piecewise_top hA.compl,
    fun σ hσ ↦ ?_⟩
  · have := hC.to_subtype
    refine (hτ.piecewise_top hA).isAccessibleTime_of_subset_iUnion
      (fun σ : C ↦ σ.val.property.isAccessibleTime) fun p hp ↦ ?_
    rw [stochGraph_piecewise_top] at hp
    obtain ⟨σ, hσ, hpσ⟩ := mem_iUnion₂.1 hp.2.2
    exact mem_iUnion.2 ⟨⟨σ, hσ⟩, mem_stochGraph.2 ((mem_stochGraph.1 hp.1).trans hpσ.1)⟩
  · refine measure_mono_null (fun ω hω ↦ ?_) (ae_subset.1 (hCE ⟨σ, hσ⟩))
    by_cases h : ω ∈ ⋃ σ ∈ C, E σ
    · exact absurd (hω.1.trans_lt hω.2) (by
        rw [piecewise_eq_of_notMem _ _ _ (notMem_compl_iff.2 h)]; exact lt_irrefl _)
    · rw [mem_ofPred_eq, piecewise_eq_of_mem _ _ _ (mem_compl h)] at hω
      exact ⟨⟨hω.1, hω.1.trans_lt hω.2⟩, h⟩

/-- Countably many stopping times can be replaced by a sequence of stopping times, each accessible
or totally inaccessible, with pairwise disjoint graphs and the same union of graphs. -/
theorem exists_isAccessibleTime_or_isTotallyInaccessibleTime_pairwise_disjoint [SFinite P]
    [Countable κ] {σ : κ → Ω → WithTop ι} (hσ : ∀ k, IsStoppingTime 𝓕 (σ k)) :
    ∃ σ' : ℕ → Ω → WithTop ι,
      (∀ n, IsAccessibleTime 𝓕 (σ' n) ∨ IsTotallyInaccessibleTime 𝓕 (σ' n) P) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (σ' n)) ∧
      ⋃ n, stochGraph (σ' n) = ⋃ k, stochGraph (σ k) := by
  classical
  obtain ⟨T, hT, hdisj, hTσ⟩ := exists_isStoppingTime_pairwise_disjoint_stochGraph hσ
  choose A _ _ hacc hinacc using
    fun n ↦ (hT n).exists_isAccessibleTime_isTotallyInaccessibleTime (P := P)
  -- The two parts of the `n`-th time are indexed by `(true, n)` and `(false, n)`.
  let S (q : Bool × ℕ) : Ω → WithTop ι :=
    (cond q.1 (A q.2) (A q.2)ᶜ).piecewise (T q.2) fun _ ↦ ⊤
  have hS : Pairwise (Disjoint on fun q ↦ stochGraph (S q)) := by
    rintro ⟨b, n⟩ ⟨c, m⟩ h
    simp only [onFun, S, stochGraph_piecewise_top]
    by_cases hnm : n = m
    · subst hnm
      refine disjoint_left.2 fun p hp hp' ↦ ?_
      cases b <;> cases c <;> simp_all
    · exact (hdisj hnm).mono inter_subset_left inter_subset_left
  have hS' (q) : IsAccessibleTime 𝓕 (S q) ∨ IsTotallyInaccessibleTime 𝓕 (S q) P := by
    obtain ⟨_ | _, n⟩ := q
    · exact .inr (by convert! hinacc n using 2)
    · exact .inl (by convert! hacc n using 2)
  refine ⟨fun n ↦ S (Equiv.boolProdNatEquivNat.symm n), fun n ↦ hS' _,
    hS.comp_of_injective Equiv.boolProdNatEquivNat.symm.injective, ?_⟩
  · rw [Equiv.boolProdNatEquivNat.symm.surjective.iUnion_comp fun q ↦ stochGraph (S q), ← hTσ]
    ext p
    simp only [S, stochGraph_piecewise_top, mem_iUnion, Prod.exists, Bool.exists_bool]
    by_cases h : ∃ n, p ∈ stochGraph (T n) <;> simp_all [← exists_or, ← and_or_left, em']

end LinearOrder

end MeasureTheory
