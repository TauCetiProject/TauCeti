/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Time
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Process.Stopping

/-!
# Accessible and totally inaccessible times

A stopping time is accessible (`MeasureTheory.IsAccessibleTime`) if its graph is covered by the
graphs of countably many predictable times. It is totally inaccessible
(`MeasureTheory.IsTotallyInaccessibleTime`) for a measure `P` if it meets every predictable time
with probability zero: `P {τ = σ < ∞} = 0` for every predictable time `σ`. Predictable times are
accessible, and so is every stopping time with countable range, since constants are predictable. In
particular every stopping time on `ℕ` is accessible, and is totally inaccessible only if it is
almost surely infinite.

If `P` is s-finite, every stopping time `τ` splits into these two kinds: there is an event `A`,
known at `τ`, such that the restriction `τ_A`, equal to `τ` on `A` and to `∞` elsewhere, is
accessible and `τ_{Aᶜ}` is totally inaccessible. For any measure `P`, such an event `A` is unique up
to a null set on `{τ < ∞}`. Neither statement requires right continuity or completeness of the
filtration.

The results on countable families of stopping times also assume `P` s-finite. They are the form
in which the decomposition is applied to the jumps of a càdlàg process: the jump times are exhausted
by countably many stopping times, which can then be chosen accessible or totally inaccessible with
disjoint graphs, or be covered by the disjoint graphs of predictable and of totally inaccessible
times.

## Main definitions and results

* `MeasureTheory.IsAccessibleTime`, `MeasureTheory.IsTotallyInaccessibleTime`: the two classes of
  stopping times.
* `MeasureTheory.exists_isPredictableTime_pairwise_disjoint_stochGraph`: the graphs of countably
  many predictable times can be made pairwise disjoint without changing their union.
* `MeasureTheory.IsTotallyInaccessibleTime.measure_snd_image_stochGraph_inter_stochGraph_eq_zero`:
  the graphs of a totally inaccessible time and of an accessible time meet in an evanescent set.
* `MeasureTheory.IsStoppingTime.exists_isAccessibleTime_isTotallyInaccessibleTime` and
  `MeasureTheory.measure_symmDiff_inter_eq_zero_of_isAccessibleTime`: existence, for an s-finite
  measure, and uniqueness, for any measure, of the decomposition of a stopping time.
* `MeasureTheory.exists_isAccessibleTime_or_isTotallyInaccessibleTime_iUnion_stochGraph_eq`: for
  an s-finite measure, the union of the graphs of countably many stopping times is a countable
  disjoint union of graphs of accessible or totally inaccessible times.
* `MeasureTheory.exists_isPredictableTime_isTotallyInaccessibleTime_iUnion_stochGraph_subset`: for
  an s-finite measure, this union is also covered by countably many disjoint graphs of
  predictable times and of totally inaccessible times, the latter contained in it.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter IV, §3.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982,
  Sections 7.3 and 7.6.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/AccessibleTime.lean` by Rémy Degenne, for the disjoint covers, the
intersections of graphs and the uniqueness of the decomposition. The definitions of
`IsAccessibleTime` and `IsTotallyInaccessibleTime` and the statement of the existence of the
decomposition follow file `BrownianMotion/StochasticIntegral/PredictableTime.lean` by Etienne
Marion; no code of that file was copied.
-/

public section

open Function Set
open scoped symmDiff

namespace MeasureTheory

variable {ι Ω κ : Type*} {m : MeasurableSpace Ω}

section Preorder

variable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι m} {σ τ : Ω → WithTop ι} {P : Measure Ω}

/-- A stopping time is accessible if its graph is covered by the graphs of countably many
predictable times. -/
structure IsAccessibleTime (𝓕 : Filtration ι m) (τ : Ω → WithTop ι) : Prop where
  /-- An accessible time is a stopping time. -/
  isStoppingTime : IsStoppingTime 𝓕 τ
  /-- The graph of an accessible time is covered by a sequence of graphs of predictable times. -/
  exists_stochGraph_subset : ∃ σ : ℕ → Ω → WithTop ι,
    (∀ n, IsPredictableTime 𝓕 (σ n)) ∧ stochGraph τ ⊆ ⋃ n, stochGraph (σ n)

/-- A stopping time `τ` is totally inaccessible if `P {τ = σ < ∞} = 0` for every predictable
time `σ`. -/
structure IsTotallyInaccessibleTime (𝓕 : Filtration ι m) (τ : Ω → WithTop ι) (P : Measure Ω) :
    Prop where
  /-- A totally inaccessible time is a stopping time. -/
  isStoppingTime : IsStoppingTime 𝓕 τ
  /-- A totally inaccessible time is almost surely different from a given predictable time where
  that time is finite. -/
  measure_eq_ne_top_eq_zero : ∀ σ, IsPredictableTime 𝓕 σ → P {ω | τ ω = σ ω ∧ σ ω ≠ ⊤} = 0

/-! ### Accessible times -/

/-- A stopping time whose graph is covered by the graphs of a countable family of predictable times
is accessible. -/
theorem IsStoppingTime.isAccessibleTime_of_stochGraph_subset [Countable κ]
    (hτ : IsStoppingTime 𝓕 τ) {σ : κ → Ω → WithTop ι} (hσ : ∀ k, IsPredictableTime 𝓕 (σ k))
    (h : stochGraph τ ⊆ ⋃ k, stochGraph (σ k)) : IsAccessibleTime 𝓕 τ := by
  refine ⟨hτ, ?_⟩
  cases isEmpty_or_nonempty κ with
  | inl _ => exact ⟨fun _ _ ↦ ⊤, fun _ ↦ .top 𝓕, h.trans (by simp)⟩
  | inr _ =>
    obtain ⟨f, hf⟩ := exists_surjective_nat κ
    exact ⟨σ ∘ f, fun n ↦ hσ (f n), h.trans (hf.iUnion_comp fun k ↦ stochGraph (σ k)).ge⟩

/-- A predictable time is accessible. -/
theorem IsPredictableTime.isAccessibleTime (hτ : IsPredictableTime 𝓕 τ) : IsAccessibleTime 𝓕 τ :=
  hτ.isStoppingTime.isAccessibleTime_of_stochGraph_subset (fun _ : Unit ↦ hτ)
    (subset_iUnion (fun _ : Unit ↦ stochGraph τ) ())

/-- A stopping time whose graph is contained in the graph of an accessible time is accessible. -/
theorem IsAccessibleTime.of_stochGraph_subset (hτ : IsAccessibleTime 𝓕 τ)
    (hσ : IsStoppingTime 𝓕 σ) (h : stochGraph σ ⊆ stochGraph τ) : IsAccessibleTime 𝓕 σ :=
  let ⟨ρ, hρ, hτρ⟩ := hτ.exists_stochGraph_subset
  ⟨hσ, ρ, hρ, h.trans hτρ⟩

/-! ### Totally inaccessible times -/

namespace IsTotallyInaccessibleTime

/-- The graph of a totally inaccessible time meets the graph of a predictable time in an evanescent
set. -/
theorem measure_snd_image_stochGraph_inter_stochGraph_eq_zero_of_isPredictableTime
    (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hσ : IsPredictableTime 𝓕 σ) :
    P (Prod.snd '' (stochGraph τ ∩ stochGraph σ)) = 0 := by
  rw [snd_image_stochGraph_inter_stochGraph]
  exact hτ.measure_eq_ne_top_eq_zero σ hσ

/-- The graph of a totally inaccessible time meets the graph of an accessible time in an evanescent
set. -/
theorem measure_snd_image_stochGraph_inter_stochGraph_eq_zero
    (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hσ : IsAccessibleTime 𝓕 σ) :
    P (Prod.snd '' (stochGraph τ ∩ stochGraph σ)) = 0 := by
  obtain ⟨ρ, hρ, hσρ⟩ := hσ.exists_stochGraph_subset
  refine measure_mono_null (image_mono (inter_subset_inter_right _ hσρ)) ?_
  rw [inter_iUnion, image_iUnion]
  exact measure_iUnion_null fun n ↦
    hτ.measure_snd_image_stochGraph_inter_stochGraph_eq_zero_of_isPredictableTime (hρ n)

/-- A stopping time which is both accessible and totally inaccessible is almost surely infinite. -/
theorem measure_ne_top_eq_zero_of_isAccessibleTime (hτ : IsTotallyInaccessibleTime 𝓕 τ P)
    (hτ' : IsAccessibleTime 𝓕 τ) : P {ω | τ ω ≠ ⊤} = 0 := by
  simpa using hτ.measure_snd_image_stochGraph_inter_stochGraph_eq_zero hτ'

/-- A stopping time whose graph is contained in the graph of a totally inaccessible time is totally
inaccessible. -/
theorem of_stochGraph_subset (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hσ : IsStoppingTime 𝓕 σ)
    (h : stochGraph σ ⊆ stochGraph τ) : IsTotallyInaccessibleTime 𝓕 σ P := by
  refine ⟨hσ, fun π hπ ↦ ?_⟩
  rw [← snd_image_stochGraph_inter_stochGraph]
  exact measure_mono_null (image_mono (inter_subset_inter_left _ h))
    (hτ.measure_snd_image_stochGraph_inter_stochGraph_eq_zero_of_isPredictableTime hπ)

end IsTotallyInaccessibleTime

/-- An almost surely infinite stopping time is totally inaccessible. -/
theorem IsStoppingTime.isTotallyInaccessibleTime_of_measure_ne_top_eq_zero
    (hτ : IsStoppingTime 𝓕 τ) (h : P {ω | τ ω ≠ ⊤} = 0) : IsTotallyInaccessibleTime 𝓕 τ P :=
  ⟨hτ, fun _ _ ↦ measure_mono_null (fun _ hω ↦ hω.1.trans_ne hω.2) h⟩

/-- An accessible time is totally inaccessible if and only if it is almost surely infinite. -/
theorem IsAccessibleTime.isTotallyInaccessibleTime_iff (hτ : IsAccessibleTime 𝓕 τ) :
    IsTotallyInaccessibleTime 𝓕 τ P ↔ P {ω | τ ω ≠ ⊤} = 0 :=
  ⟨fun h ↦ h.measure_ne_top_eq_zero_of_isAccessibleTime hτ,
    hτ.isStoppingTime.isTotallyInaccessibleTime_of_measure_ne_top_eq_zero⟩

/-- **Uniqueness of the decomposition of a stopping time** into an accessible and a totally
inaccessible part. If the restrictions `τ_A` and `τ_B` are accessible while `τ_{Aᶜ}` and `τ_{Bᶜ}`
are totally inaccessible, then `A` and `B` agree almost surely on `{τ < ∞}`. -/
theorem measure_symmDiff_inter_eq_zero_of_isAccessibleTime {A B : Set Ω}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ Aᶜ)]
    [DecidablePred (· ∈ B)] [DecidablePred (· ∈ Bᶜ)]
    (hA : IsAccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤))
    (hAc : IsTotallyInaccessibleTime 𝓕 (Aᶜ.piecewise τ fun _ ↦ ⊤) P)
    (hB : IsAccessibleTime 𝓕 (B.piecewise τ fun _ ↦ ⊤))
    (hBc : IsTotallyInaccessibleTime 𝓕 (Bᶜ.piecewise τ fun _ ↦ ⊤) P) :
    P (A ∆ B ∩ {ω | τ ω ≠ ⊤}) = 0 := by
  -- The graphs of `τ_{Bᶜ}` and `τ_A` meet over `(A \ B) ∩ {τ < ∞}`, and symmetrically.
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null
    (hBc.measure_snd_image_stochGraph_inter_stochGraph_eq_zero hA)
    (hAc.measure_snd_image_stochGraph_inter_stochGraph_eq_zero hB))
  simp only [snd_image_stochGraph_inter_stochGraph]
  obtain ⟨⟨hωA, hωB⟩ | ⟨hωB, hωA⟩, hω⟩ := hω
  · exact .inl (by simpa [hωA, hωB] using hω)
  · exact .inr (by simpa [hωA, hωB] using hω)

end Preorder

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι m} {τ : Ω → WithTop ι}

/-- A stopping time with countable range is accessible: its graph is covered by the graphs of
constant times. This applies to every stopping time if the time set is countable. -/
theorem IsStoppingTime.isAccessibleTime_of_countable_range [FirstCountableTopology ι]
    (hτ : IsStoppingTime 𝓕 τ) (h : (range τ).Countable) : IsAccessibleTime 𝓕 τ :=
  have := h.to_subtype
  hτ.isAccessibleTime_of_stochGraph_subset (σ := fun t : range τ ↦ fun _ ↦ t)
    (fun t ↦ .const 𝓕 t) fun p hp ↦
      mem_iUnion.2 ⟨⟨τ p.2, mem_range_self p.2⟩, mem_stochGraph.2 (mem_stochGraph.1 hp)⟩

variable [SecondCountableTopology ι]

/-! ### Disjoint graphs -/

/-- The union of the graphs of countably many random times of some class is the disjoint union of
the graphs of a sequence of times of the class, if the class contains the infinite time and is
stable under the restriction of the `n`-th time of a sequence to the event where it differs from
the previous ones. -/
private theorem exists_seq_pairwise_disjoint_stochGraph {ι : Type*} [Countable κ]
    {p : (Ω → WithTop ι) → Prop} (hp_top : p fun _ ↦ ⊤)
    (hp : ∀ θ : ℕ → Ω → WithTop ι, (∀ n, p (θ n)) → ∀ n,
      ∀ [DecidablePred (· ∈ {ω | ∀ m < n, θ m ω ≠ θ n ω})],
        p ({ω | ∀ m < n, θ m ω ≠ θ n ω}.piecewise (θ n) fun _ ↦ ⊤))
    {σ : κ → Ω → WithTop ι} (hσ : ∀ k, p (σ k)) :
    ∃ σ' : ℕ → Ω → WithTop ι, (∀ n, p (σ' n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (σ' n)) ∧
      ⋃ n, stochGraph (σ' n) = ⋃ k, stochGraph (σ k) := by
  classical
  obtain ⟨θ, hθ, hθσ⟩ : ∃ θ : ℕ → Ω → WithTop ι, (∀ n, p (θ n)) ∧
      ⋃ n, stochGraph (θ n) = ⋃ k, stochGraph (σ k) := by
    cases isEmpty_or_nonempty κ with
    | inl _ => exact ⟨fun _ _ ↦ ⊤, fun _ ↦ hp_top, by ext; simp⟩
    | inr _ =>
      obtain ⟨f, hf⟩ := exists_surjective_nat κ
      exact ⟨σ ∘ f, fun n ↦ hσ (f n), hf.iUnion_comp fun k ↦ stochGraph (σ k)⟩
  have hgraph (n : ℕ) : stochGraph ({ω | ∀ m < n, θ m ω ≠ θ n ω}.piecewise (θ n) fun _ ↦ ⊤) =
      disjointed (fun n ↦ stochGraph (θ n)) n := by
    rw [stochGraph_piecewise_top, disjointed_eq_inter_compl]
    ext q
    simp +contextual [eq_comm]
  refine ⟨fun n ↦ {ω | ∀ m < n, θ m ω ≠ θ n ω}.piecewise (θ n) fun _ ↦ ⊤,
    fun n ↦ hp θ hθ n, ?_, ?_⟩
  · simpa only [hgraph] using disjoint_disjointed _
  · simp only [hgraph, iUnion_disjointed, hθσ]

/-- The graphs of countably many predictable times can be replaced by the pairwise disjoint graphs
of a sequence of predictable times with the same union. -/
theorem exists_isPredictableTime_pairwise_disjoint_stochGraph [Countable κ]
    {σ : κ → Ω → WithTop ι} (hσ : ∀ k, IsPredictableTime 𝓕 (σ k)) :
    ∃ σ' : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (σ' n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (σ' n)) ∧
      ⋃ n, stochGraph (σ' n) = ⋃ k, stochGraph (σ k) := by
  refine exists_seq_pairwise_disjoint_stochGraph (.top 𝓕) (fun θ hθ n _ ↦ ?_) hσ
  refine (hθ n).piecewise_top ?_
  simp only [ofPred_forall]
  exact .iInter fun m ↦ .iInter fun _ ↦ ((hθ m).measurableSet_leftMeasurableSpace_eq (θ n)).compl

/-- The graph of an accessible time is covered by the pairwise disjoint graphs of a sequence of
predictable times. -/
theorem IsAccessibleTime.exists_pairwise_disjoint_stochGraph_subset
    (hτ : IsAccessibleTime 𝓕 τ) :
    ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (σ n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (σ n)) ∧ stochGraph τ ⊆ ⋃ n, stochGraph (σ n) := by
  obtain ⟨σ, hσ, hτσ⟩ := hτ.exists_stochGraph_subset
  obtain ⟨σ', hσ', hdisj, heq⟩ := exists_isPredictableTime_pairwise_disjoint_stochGraph hσ
  exact ⟨σ', hσ', hdisj, hτσ.trans heq.ge⟩

/-! ### The decomposition of a stopping time -/

open scoped Classical in
/-- **Decomposition of a stopping time** into an accessible and a totally inaccessible part. For an
s-finite measure, there is an event `A`, known at the stopping time `τ` and contained in `{τ < ∞}`,
such that the restriction of `τ` to `A` is accessible and its restriction to `Aᶜ` is totally
inaccessible. -/
theorem IsStoppingTime.exists_isAccessibleTime_isTotallyInaccessibleTime
    (hτ : IsStoppingTime 𝓕 τ) (P : Measure Ω) [SFinite P] :
    ∃ A, MeasurableSet[hτ.measurableSpace] A ∧ A ⊆ {ω | τ ω ≠ ⊤} ∧
      IsAccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤) ∧
      IsTotallyInaccessibleTime 𝓕 (Aᶜ.piecewise τ fun _ ↦ ⊤) P := by
  -- `A` is an essential union of the events `{σ = τ < ∞}` over all predictable times `σ`.
  let E (σ : {σ // IsPredictableTime 𝓕 σ}) : Set Ω := {ω | σ.val ω = τ ω ∧ τ ω ≠ ⊤}
  have hE (σ : {σ // IsPredictableTime 𝓕 σ}) : MeasurableSet[hτ.measurableSpace] (E σ) :=
    hτ.leftMeasurableSpace_le _ ((σ.property.measurableSet_leftMeasurableSpace_eq τ).inter
      (𝓕.measurableSet_leftMeasurableSpace_eq_top τ).compl)
  obtain ⟨D, hD, hED⟩ := Measure.exists_ae_subset_biUnion_countable_of_nullMeasurableSet P E
    fun σ ↦ (hτ.measurableSpace_le _ (hE σ)).nullMeasurableSet
  obtain ⟨A, hAD⟩ : ∃ A, A = ⋃ σ ∈ D, E σ := ⟨_, rfl⟩
  have hA : MeasurableSet[hτ.measurableSpace] A := hAD ▸ .biUnion hD fun σ _ ↦ hE σ
  have := hD.to_subtype
  refine ⟨A, hA, hAD ▸ iUnion₂_subset fun σ _ _ hω ↦ hω.2, ?_, hτ.piecewise_top hA.compl,
    fun π hπ ↦ ?_⟩
  · refine (hτ.piecewise_top hA).isAccessibleTime_of_stochGraph_subset
      (fun σ : D ↦ σ.val.property) fun p hp ↦ ?_
    rw [stochGraph_piecewise_top, hAD] at hp
    obtain ⟨σ, hσ, hσp⟩ := mem_iUnion₂.1 hp.2.2
    exact mem_iUnion.2 ⟨⟨σ, hσ⟩, mem_stochGraph.2 ((mem_stochGraph.1 hp.1).trans hσp.1.symm)⟩
  · -- A predictable time `π` only meets `τ` outside `A` on a null set.
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_subset.1 (hAD ▸ hED ⟨π, hπ⟩))
    obtain ⟨hωπ, hωtop⟩ := hω
    by_cases hωA : ω ∈ A
    · exact absurd (by simpa [hωA] using hωπ.symm) hωtop
    · have hτπ : τ ω = π ω := by simpa [hωA] using hωπ
      exact ⟨⟨hτπ.symm, hτπ.trans_ne hωtop⟩, hωA⟩

/-! ### Countable families of stopping times -/

/-- The union of the graphs of countably many stopping times is, for an s-finite measure, the
disjoint union of the graphs of a sequence of stopping times, each of them accessible or totally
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
  let p (τ : Ω → WithTop ι) : Prop := IsAccessibleTime 𝓕 τ ∨ IsTotallyInaccessibleTime 𝓕 τ P
  have hp (θ : ℕ → Ω → WithTop ι) (hθ : ∀ n, p (θ n)) (n : ℕ)
      [DecidablePred (· ∈ {ω | ∀ m < n, θ m ω ≠ θ n ω})] :
      p ({ω | ∀ m < n, θ m ω ≠ θ n ω}.piecewise (θ n) fun _ ↦ ⊤) := by
    have hθ' (m : ℕ) : IsStoppingTime 𝓕 (θ m) :=
      (hθ m).elim IsAccessibleTime.isStoppingTime IsTotallyInaccessibleTime.isStoppingTime
    have hB : MeasurableSet[(hθ' n).measurableSpace] {ω | ∀ m < n, θ m ω ≠ θ n ω} := by
      have h (m : ℕ) : MeasurableSet[(hθ' n).measurableSpace] {ω | θ m ω = θ n ω} := by
        simpa only [eq_comm] using (hθ' n).measurableSet_eq_stopping_time (hθ' m)
      simp only [ofPred_forall]
      exact .iInter fun m ↦ .iInter fun _ ↦ (h m).compl
    have hsub := (stochGraph_piecewise_top (θ n) {ω | ∀ m < n, θ m ω ≠ θ n ω}).trans_subset
      inter_subset_left
    exact (hθ n).imp (·.of_stochGraph_subset ((hθ' n).piecewise_top hB) hsub)
      (·.of_stochGraph_subset ((hθ' n).piecewise_top hB) hsub)
  -- Make the graphs of the two parts of all the times `T k` disjoint.
  obtain ⟨S, hS, hSd, hSU⟩ := exists_seq_pairwise_disjoint_stochGraph
    (σ := Sum.elim (fun k ↦ (A k).piecewise (T k) fun _ ↦ ⊤)
      fun k ↦ (A k)ᶜ.piecewise (T k) fun _ ↦ ⊤)
    (.inl (IsPredictableTime.top 𝓕).isAccessibleTime) hp
    (Sum.forall.2 ⟨fun k ↦ .inl (hacc k), fun k ↦ .inr (hinacc k)⟩)
  refine ⟨S, hS, hSd, hSU.trans ?_⟩
  simp only [iUnion_sum, Sum.elim_inl, Sum.elim_inr, ← iUnion_union_distrib,
    stochGraph_piecewise_top, ← inter_union_distrib_left, ← prod_union, union_compl_self,
    univ_prod_univ, inter_univ]

/-- For an s-finite measure, the graphs of countably many stopping times are covered by the graphs
of a sequence of predictable times and of a sequence of totally inaccessible times, all of them
pairwise disjoint. The graphs of the totally inaccessible times are contained in the union of the
given graphs. -/
theorem exists_isPredictableTime_isTotallyInaccessibleTime_iUnion_stochGraph_subset [Countable κ]
    (P : Measure Ω) [SFinite P] {T : κ → Ω → WithTop ι} (hT : ∀ k, IsStoppingTime 𝓕 (T k)) :
    ∃ S R : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (S n)) ∧
      (∀ n, IsTotallyInaccessibleTime 𝓕 (R n) P) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (S n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (R n)) ∧
      (∀ i j, Disjoint (stochGraph (S i)) (stochGraph (R j))) ∧
      ⋃ k, stochGraph (T k) ⊆ (⋃ n, stochGraph (S n)) ∪ ⋃ n, stochGraph (R n) ∧
      ⋃ n, stochGraph (R n) ⊆ ⋃ k, stochGraph (T k) := by
  classical
  obtain ⟨U, hU, hUd, hUT⟩ :=
    exists_isAccessibleTime_or_isTotallyInaccessibleTime_iUnion_stochGraph_eq P hT
  have hU' (n : ℕ) : IsStoppingTime 𝓕 (U n) :=
    (hU n).elim IsAccessibleTime.isStoppingTime IsTotallyInaccessibleTime.isStoppingTime
  -- Cover the accessible times among the `U n` by disjoint graphs of predictable times `S i`.
  choose σ hσ hUσ using
    fun n : {n // IsAccessibleTime 𝓕 (U n)} ↦ n.property.exists_stochGraph_subset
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

end LinearOrder

end MeasureTheory
