/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# A measurable choice of maximizer among finitely many functions

Let `F i : Ω → β`, `i ∈ s`, be finitely many functions into a complete linear order, and rank the
indices by a map `r : ι → ℕ` that is injective on `s`. At each point `ω` choose, among the indices
at which `F i ω` attains `⨆ j ∈ s, F j ω`, the one of least rank. The set where `i` is chosen is
`TauCeti.firstMaxSet s r F i`. These sets partition `Ω` (`TauCeti.existsUnique_mem_firstMaxSet`),
and they are measurable when the `F i` are (`TauCeti.measurableSet_firstMaxSet`).

Placing a function `φ` on these sets splits it into a family with sum `φ`
(`TauCeti.sum_indicator_firstMaxSet`), whose `F`-weighted sum is `φ ⨆ i ∈ s, F i`
(`TauCeti.sum_indicator_firstMaxSet_mul`). This is how a supremum over finitely many measurable
functions is realized measurably by one of them, as in duality arguments for maximal inequalities.
-/

public section

open Set

namespace TauCeti

variable {Ω ι β : Type*} [CompleteLinearOrder β]

/-- The set where `i` is the maximizer of `F` over `s` of least rank `r`: here `i ∈ s`, `F i`
attains `⨆ j ∈ s, F j` and no `j ∈ s` of smaller rank does. It is empty when `i ∉ s`. -/
def firstMaxSet (s : Finset ι) (r : ι → ℕ) (F : ι → Ω → β) (i : ι) : Set Ω :=
  {_ω | i ∈ s} ∩ {ω | ⨆ j ∈ s, F j ω ≤ F i ω} ∩
    ⋂ j ∈ s.filter (r · < r i), {ω | F j ω < ⨆ k ∈ s, F k ω}

/-- A point lies in `firstMaxSet s r F i` when `i ∈ s`, `F i` equals the maximum over `s` there
and every `j ∈ s` of smaller rank falls short of it. -/
@[simp] theorem mem_firstMaxSet {s : Finset ι} {r : ι → ℕ} {F : ι → Ω → β} {i : ι} {ω : Ω} :
    ω ∈ firstMaxSet s r F i ↔
      i ∈ s ∧ F i ω = ⨆ j ∈ s, F j ω ∧ ∀ j ∈ s, r j < r i → F j ω < ⨆ k ∈ s, F k ω := by
  simp only [firstMaxSet, mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_filter, and_imp,
    and_assoc]
  refine and_congr_right fun hi ↦ and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.ge⟩
  exact le_antisymm (le_iSup₂ (f := fun j _ ↦ F j ω) i hi) h

/-- The sets `firstMaxSet s r F i` are measurable when every `F i` is. -/
theorem measurableSet_firstMaxSet [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] {m : MeasurableSpace Ω}
    (s : Finset ι) (r : ι → ℕ) {F : ι → Ω → β} (hF : ∀ i, Measurable (F i)) (i : ι) :
    MeasurableSet (firstMaxSet s r F i) := by
  have hM : Measurable fun ω ↦ ⨆ j ∈ s, F j ω :=
    Measurable.biSup (s : Set ι) s.countable_toSet fun j _ ↦ hF j
  exact ((MeasurableSet.const _).inter (measurableSet_le hM (hF i))).inter
    (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt (hF j) hM)

/-- If the rank `r` is injective on `s`, every point lies in exactly one of the sets
`firstMaxSet s r F i`; its index lies in `s`. -/
theorem existsUnique_mem_firstMaxSet {s : Finset ι} (hs : s.Nonempty) {r : ι → ℕ}
    (hr : InjOn r s) (F : ι → Ω → β) (ω : Ω) :
    ∃! i, ω ∈ firstMaxSet s r F i := by
  set M := ⨆ k ∈ s, F k ω
  obtain ⟨i₁, hi₁, hmax⟩ := s.exists_max_image (F · ω) hs
  set t := s.filter fun i ↦ M ≤ F i ω
  obtain ⟨i, hit, hmin⟩ := t.exists_min_image r
    ⟨i₁, Finset.mem_filter.2 ⟨hi₁, iSup₂_le hmax⟩⟩
  obtain ⟨hi, hiM⟩ := Finset.mem_filter.1 hit
  -- An index of `s` of smaller rank than the chosen maximizer does not attain the maximum.
  have hlt {j : ι} (hj : j ∈ s) (hji : r j < r i) : F j ω < M :=
    lt_of_not_ge fun hle ↦ (hmin j (Finset.mem_filter.2 ⟨hj, hle⟩)).not_gt hji
  have hiM' : F i ω = M := le_antisymm (le_iSup₂ (f := fun j _ ↦ F j ω) i hi) hiM
  refine ⟨i, mem_firstMaxSet.2 ⟨hi, hiM', fun j hj ↦ hlt hj⟩, fun j hω ↦ ?_⟩
  by_contra hji
  obtain ⟨hj, hjM, hjlt⟩ := mem_firstMaxSet.1 hω
  rcases (hr.ne hj hi hji).lt_or_gt with hji | hji
  · exact (hlt hj hji).ne hjM
  · exact (hjlt i hi hji).ne hiM'

/-- Placing `φ` on the sets `firstMaxSet s r F i`, `i ∈ s`, splits it into a family with
sum `φ`. -/
theorem sum_indicator_firstMaxSet {M : Type*} [AddCommMonoid M] {s : Finset ι} (hs : s.Nonempty)
    {r : ι → ℕ} (hr : InjOn r s) (F : ι → Ω → β) (φ : Ω → M) (ω : Ω) :
    ∑ i ∈ s, (firstMaxSet s r F i).indicator φ ω = φ ω := by
  obtain ⟨i, hωi, huniq⟩ := existsUnique_mem_firstMaxSet hs hr F ω
  have hi : i ∈ s := (mem_firstMaxSet.1 hωi).1
  have hωj (j : ι) (hji : j ≠ i) : ω ∉ firstMaxSet s r F j := fun h ↦ hji (huniq j h)
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ indicator_of_notMem (hωj j hji) _,
    indicator_of_mem hωi]

/-- Placing `φ` on the sets `firstMaxSet s r F i`, `i ∈ s`, gives a family whose `F`-weighted sum
is `φ ⨆ i ∈ s, F i`. -/
theorem sum_indicator_firstMaxSet_mul [NonUnitalNonAssocSemiring β] {s : Finset ι}
    (hs : s.Nonempty) {r : ι → ℕ} (hr : InjOn r s) (F : ι → Ω → β) (φ : Ω → β) (ω : Ω) :
    ∑ i ∈ s, (firstMaxSet s r F i).indicator φ ω * F i ω = φ ω * ⨆ i ∈ s, F i ω := by
  obtain ⟨i, hωi, huniq⟩ := existsUnique_mem_firstMaxSet hs hr F ω
  have hi : i ∈ s := (mem_firstMaxSet.1 hωi).1
  have hωj (j : ι) (hji : j ≠ i) : ω ∉ firstMaxSet s r F j := fun h ↦ hji (huniq j h)
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ by
      rw [indicator_of_notMem (hωj j hji), zero_mul],
    indicator_of_mem hωi, (mem_firstMaxSet.1 hωi).2.1]

end TauCeti
