/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SmallestArgmin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Disjointed

/-!
# Measurable selection for covers and countable minima

A finite measurable cover of a space admits a measurable choice of a cover index containing
each point. In particular pairwise disjoint measurable sets inside a finite measurable cover are
refined by a measurable finite label
(`MeasureTheory.exists_measurable_label_of_pairwise_disjoint`). An open cover of a compact set, with
an arbitrary index set, admits a measurable choice with finitely many values
(`IsCompact.exists_measurable_mem_open_cover`). A countable family of functions
attaining its minimum at every point, whose pairwise comparison sets are measurable, admits a
measurable minimizing selector. For a finite family
indexed by a linear order, the smallest minimizing index `TauCeti.smallestArgmin` is measurable.
-/

public section

open Set

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- A finite measurable cover has a measurable selector of a set containing each point. -/
theorem exists_measurable_mem_fin_cover {n : ℕ} {F : Fin n → Set X}
    (hF : ∀ i, MeasurableSet (F i)) (hcover : ∀ x, ∃ i, x ∈ F i) :
    ∃ a : X → Fin n, Measurable a ∧ ∀ x, x ∈ F (a x) := by
  classical
  have hmem (x : X) : ∃ i, x ∈ disjointed F i := by
    simpa only [← mem_iUnion, iUnion_disjointed] using hcover x
  choose a ha using hmem
  refine ⟨a, measurable_to_countable' fun i ↦ ?_, fun x ↦ disjointed_subset F (a x) (ha x)⟩
  have hpre : a ⁻¹' {i} = disjointed F i := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ ha x, fun hx ↦ by
      by_contra h
      exact Set.disjoint_left.1 (disjoint_disjointed F h) (ha x) hx⟩
  rw [hpre, disjointed_eq_inter_compl]
  exact (hF i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hF j).compl)

/-- **A measurable label refining disjoint sets.** Let `B i ⊆ B₂ i` be measurable sets, the `B i`
pairwise disjoint and the `B₂ i` covering. There is a measurable label `ℓ` sending every point of
`B i` to `i` and every point `y` to an index whose set `B₂` contains `y`: a measurable selector of
the cover by the sets `B i ∪ ((⋃ j, B j)ᶜ ∩ B₂ i)`. -/
theorem exists_measurable_label_of_pairwise_disjoint {N : ℕ} {B B₂ : Fin N → Set X}
    (hB : ∀ i, MeasurableSet (B i)) (hB₂ : ∀ i, MeasurableSet (B₂ i)) (hBB₂ : ∀ i, B i ⊆ B₂ i)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hcov : ∀ y, ∃ i, y ∈ B₂ i) :
    ∃ ℓ : X → Fin N, Measurable ℓ ∧ (∀ i, B i ⊆ ℓ ⁻¹' {i}) ∧ ∀ y, y ∈ B₂ (ℓ y) := by
  obtain ⟨ℓ, hℓ, hF⟩ := exists_measurable_mem_fin_cover
    (F := fun i ↦ B i ∪ ((⋃ j, B j)ᶜ ∩ B₂ i))
    (fun i ↦ (hB i).union ((MeasurableSet.iUnion hB).compl.inter (hB₂ i))) fun y ↦ by
      by_cases hy : y ∈ ⋃ j, B j
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact ⟨i, Or.inl hi⟩
      · obtain ⟨i, hi⟩ := hcov y
        exact ⟨i, Or.inr ⟨hy, hi⟩⟩
  refine ⟨ℓ, hℓ, fun i z hz ↦ ?_, fun y ↦ (hF y).elim (fun h ↦ hBB₂ _ h) fun h ↦ h.2⟩
  -- A point of `B i` lies in no other `B j`, so its label is `i`.
  have hzℓ : z ∈ B (ℓ z) := (hF z).resolve_right fun h ↦ h.1 (mem_iUnion.2 ⟨i, hz⟩)
  rw [mem_preimage, mem_singleton_iff]
  by_contra hne
  exact (hdisj hne).ne_of_mem hzℓ hz rfl

end MeasureTheory

/-- Let the open sets `U a`, `a ∈ S`, cover the compact set `C`. Then an index `a ∈ S` with
`y ∈ U a` can be chosen for `y ∈ C` measurably and from finitely many values. For `y ∉ C` the choice
is either such an index or a given `a₀`. -/
theorem IsCompact.exists_measurable_mem_open_cover {X α : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X} (hC : IsCompact C) {S : Set α}
    {U : α → Set X} (hU : ∀ a ∈ S, IsOpen (U a)) (hCU : ∀ y ∈ C, ∃ a ∈ S, y ∈ U a) (a₀ : α) :
    ∃ (n : ℕ) (a : Fin n → α) (p : X → Fin n), Measurable p ∧ (∀ i, a i = a₀ ∨ a i ∈ S) ∧
      ∀ y, (a (p y) ∈ S ∧ y ∈ U (a (p y))) ∨ (a (p y) = a₀ ∧ y ∉ C) := by
  classical
  obtain ⟨t, htS, ht, hCt⟩ := hC.elim_finite_subcover_image hU
    (fun y hy ↦ by simpa using hCU y hy)
  have := ht.fintype
  let e := Fintype.equivFin (Option t)
  -- The complement of the finite subcover, with index `none`, completes it to a cover of `X`.
  let F (i : Fin (Fintype.card (Option t))) : Set X :=
    (e.symm i).elim (⋃ a ∈ t, U a)ᶜ fun a ↦ U a
  obtain ⟨p, hp, hpF⟩ := MeasureTheory.exists_measurable_mem_fin_cover (F := F)
    (fun i ↦ by
      rcases h : e.symm i with _ | a
      · simpa only [F, h, Option.elim_none, Option.elim_some] using
          (isOpen_biUnion fun a ha ↦ hU a (htS ha)).measurableSet.compl
      · simpa only [F, h, Option.elim_none, Option.elim_some] using
          (hU a (htS a.property)).measurableSet)
    fun y ↦ by
      by_cases hy : y ∈ ⋃ a ∈ t, U a
      · obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
        exact ⟨e (some ⟨a, ha⟩), by simpa [F] using hya⟩
      · exact ⟨e none, by simpa [F] using hy⟩
  refine ⟨_, fun i ↦ (e.symm i).elim a₀ Subtype.val, p, hp, fun i ↦ ?_, fun y ↦ ?_⟩
  · rcases h : e.symm i with _ | a
    · simp [h]
    · simpa [h] using Or.inr (htS a.property)
  · have h := hpF y
    rcases h' : e.symm (p y) with _ | a
    · simp only [F, h', Option.elim_none] at h
      exact Or.inr ⟨by simp [h'], fun hy ↦ h (hCt hy)⟩
    · exact Or.inl ⟨by simpa [h'] using htS a.property, by simpa [F, h'] using h⟩

namespace TauCeti

section Selector

variable {X M β : Type*} [MeasurableSpace X] [Countable M] [MeasurableSpace M] [LE β]

/-- **Measurable minimizing selector.** Let `c x m` be indexed by `m` in a countable type, with
measurable comparison sets `{x | c x m ≤ c x m'}` (for instance, measurable functions into a
second-countable order-closed space, by `measurableSet_le`), and attaining their minimum at every
`x`. Then there is a measurable `mh` with `mh x` a minimizer of `c x`. -/
theorem exists_measurable_forall_le (c : X → M → β)
    (hc : ∀ m m', MeasurableSet {x | c x m ≤ c x m'})
    (hatt : ∀ x, ∃ m, ∀ m', c x m ≤ c x m') :
    ∃ mh : X → M, Measurable mh ∧ ∀ x m, c x (mh x) ≤ c x m := by
  -- The selector takes the first minimizer in an enumeration of the index type.
  obtain ⟨e, he⟩ := exists_injective_nat M
  set A : X → Set M := fun x ↦ {m | ∀ m', c x m ≤ c x m'} with hA
  have hne (x : X) : (A x).Nonempty := hatt x
  have hmin (x : X) : ∃ m ∈ A x, ∀ m' ∈ A x, e m ≤ e m' := by
    obtain ⟨m, hm, hle⟩ := (measure e).wf.has_min (A x) (hne x)
    exact ⟨m, hm, fun m' hm' ↦ not_lt.1 (hle m' hm')⟩
  choose mh hmh hle using hmin
  have hAm (m : M) : MeasurableSet {x | m ∈ A x} := by
    have : {x | m ∈ A x} = ⋂ m', {x | c x m ≤ c x m'} := by ext; simp [hA]
    rw [this]
    exact MeasurableSet.iInter fun m' ↦ hc m m'
  refine ⟨mh, measurable_to_countable' fun m ↦ ?_, fun x ↦ hmh x⟩
  have : mh ⁻¹' {m} = {x | m ∈ A x} ∩ ⋂ m', {x | m' ∈ A x → e m ≤ e m'} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    refine ⟨fun h ↦ h ▸ ⟨hmh x, hle x⟩, fun h ↦ he ?_⟩
    exact le_antisymm (hle x m h.1) (h.2 _ (hmh x))
  rw [this]
  refine (hAm m).inter (MeasurableSet.iInter fun m' ↦ ?_)
  by_cases h : e m ≤ e m'
  · simp [h]
  · simp only [h, imp_false]
    exact (hAm m').compl

end Selector

/-- The smallest minimizing index of a finite family of functions is measurable if the sets
comparing two members of the family are. -/
theorem measurable_smallestArgmin {X ι α : Type*} [MeasurableSpace X] [MeasurableSpace ι]
    [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder α] {c : X → ι → α}
    (hc : ∀ i j, MeasurableSet {x | c x i ≤ c x j}) :
    Measurable fun x ↦ smallestArgmin (c x) := by
  refine measurable_to_countable' fun j ↦ ?_
  have : (fun x ↦ smallestArgmin (c x)) ⁻¹' {j} =
      (⋂ i, {x | c x j ≤ c x i}) ∩ ⋂ i, ⋂ (_ : i < j), {x | c x i ≤ c x j}ᶜ := by
    ext x
    simp [smallestArgmin_eq_iff]
  rw [this]
  exact (MeasurableSet.iInter fun i ↦ hc j i).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (hc i j).compl)

end TauCeti
