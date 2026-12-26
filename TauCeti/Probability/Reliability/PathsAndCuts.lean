/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Reliability.AliveSet
import Mathlib.Tactic.Ring

/-!
# Dual systems, minimal paths and cuts, and the system lifetime

This module develops the combinatorial dual, minimal path sets, minimal cut sets, parallel and
series systems, and the lifetime of a monotone system of components.

For a system `W : Finset (Finset ι)` on a finite type `ι` of components:

* `dual W` is the family of sets `s` whose complement `sᶜ` is not in `W`, i.e., the sets whose
  failure, with all other components working, makes the system fail.
* `minimalPaths W` is the family of working sets none of whose proper subsets is a working set.
* `minimalCuts W` is `minimalPaths (dual W)`.
* `parallelSystem ι` is the family of nonempty sets of components; its dual is the series system
  `{Finset.univ}`.
* `lifetime W x` is `⨆ P : W, ⨅ i : (P : Finset ι), x i`, the largest over working sets of the
  smallest component lifetime in the set.

## Main definitions

* `TauCeti.Reliability.dual`: the dual system of `W`.
* `TauCeti.Reliability.minimalPaths`: the minimal path sets of `W`.
* `TauCeti.Reliability.minimalCuts`: the minimal cut sets of `W`.
* `TauCeti.Reliability.parallelSystem`: the parallel system on `ι`.
* `TauCeti.Reliability.lifetime`: the system lifetime induced by component lifetimes `x : ι → ℝ`.

## Main statements

* `TauCeti.Reliability.dual_dual`: `dual` is an involution.
* `TauCeti.Reliability.isUpperSet_dual`, `TauCeti.Reliability.isMonotoneSystem_dual`,
  `TauCeti.Reliability.isCoherent_dual`: `dual` preserves closure upwards, monotonicity, and
  coherence.
* `TauCeti.Reliability.reliability_dual`: `reliability (dual W) p = 1 - reliability W (1 - p)`.
* `TauCeti.Reliability.reliability_parallelSystem`:
  `reliability (parallelSystem ι) p = 1 - ∏ i, (1 - p i)`.
* `TauCeti.Reliability.mem_iff_exists_minimalPath_subset`: for `W` closed upwards, `s ∈ W`
  exactly when `s` contains a minimal path set.
* `TauCeti.Reliability.mem_iff_forall_minimalCut_nonempty_inter`: for `W` closed upwards, `s ∈ W`
  exactly when `s` meets every minimal cut set.
* `TauCeti.Reliability.lt_lifetime_iff_aliveSet_mem`: for a monotone system `W`,
  `t < lifetime W x` exactly when `aliveSet t x ∈ W`.
* `TauCeti.Reliability.lifetime_eq_lifetime_minimalPaths`,
  `TauCeti.Reliability.lifetime_eq_iInf_minimalCuts`: the path and cut representations of the
  system lifetime.
* `TauCeti.Reliability.measurable_lifetime`: `lifetime W` is measurable.
* `TauCeti.Reliability.measureReal_lifetime_gt`,
  `TauCeti.Reliability.measureReal_map_lifetime_Ioi`: for a monotone system of independent
  components of laws `ν i`, the survival function of the system lifetime is `reliability W`
  evaluated at the component survival probabilities.

## References

* P. Y. Mteza, *Bounds for the reliability of binary coherent systems*, MSc dissertation,
  University of the Witwatersrand, 2013, http://hdl.handle.net/10539/13430:
  Sections 2.2–2.4 and 2.9.
-/

public section

open Finset MeasureTheory Set

namespace TauCeti.Reliability

variable {ι : Type*}

/-! ### Dual system -/

section Dual

variable [Fintype ι] [DecidableEq ι]

/-- The dual system of `W`: `s` belongs to `dual W` exactly when the system fails once all
components in `s` fail and all other components work. -/
def dual (W : Finset (Finset ι)) : Finset (Finset ι) :=
  Finset.univ.filter fun s ↦ sᶜ ∉ W

/-- Unfolding lemma for `dual`. -/
theorem dual_def (W : Finset (Finset ι)) :
    dual W = Finset.univ.filter fun s ↦ sᶜ ∉ W :=
  (rfl)

/-- A set belongs to `dual W` exactly when its complement does not belong to `W`. -/
@[simp]
theorem mem_dual {W : Finset (Finset ι)} {s : Finset ι} : s ∈ dual W ↔ sᶜ ∉ W := by
  simp [dual]

/-- Taking the dual twice recovers the original system. -/
@[simp]
theorem dual_dual (W : Finset (Finset ι)) : dual (dual W) = W := by
  ext s
  simp

/-- The dual of the empty system is the family of all sets. -/
@[simp]
theorem dual_empty : dual (∅ : Finset (Finset ι)) = Finset.univ := by
  ext s
  simp

/-- The dual of the family of all sets is the empty system. -/
@[simp]
theorem dual_univ : dual (Finset.univ : Finset (Finset ι)) = ∅ := by
  ext s
  simp

/-- The dual of a system closed upwards is closed upwards. -/
theorem isUpperSet_dual {W : Finset (Finset ι)} (hW : IsUpperSet (W : Set (Finset ι))) :
    IsUpperSet (dual W : Set (Finset ι)) := by
  intro s t hst hs
  rw [mem_coe, mem_dual]
  intro htc
  have hs' : sᶜ ∉ W := mem_dual.mp (mem_coe.mp hs)
  exact hs' (mem_coe.mp (hW (compl_le_compl hst) (mem_coe.mpr htc)))

/-- A system is closed upwards exactly when its dual is. -/
theorem isUpperSet_dual_iff {W : Finset (Finset ι)} :
    IsUpperSet (dual W : Set (Finset ι)) ↔ IsUpperSet (W : Set (Finset ι)) :=
  ⟨fun h ↦ by simpa only [dual_dual] using isUpperSet_dual h, isUpperSet_dual⟩

/-- The dual of a monotone system is a monotone system. -/
theorem isMonotoneSystem_dual {W : Finset (Finset ι)} (hW : IsMonotoneSystem W) :
    IsMonotoneSystem (dual W) := by
  rw [isMonotoneSystem_iff]
  refine ⟨isUpperSet_dual hW.isUpperSet, ?_, ?_⟩
  · simp [hW.univ_mem]
  · simp [hW.empty_notMem]

/-- A system is monotone exactly when its dual is. -/
theorem isMonotoneSystem_dual_iff {W : Finset (Finset ι)} :
    IsMonotoneSystem (dual W) ↔ IsMonotoneSystem W :=
  ⟨fun h ↦ by simpa only [dual_dual] using isMonotoneSystem_dual h, isMonotoneSystem_dual⟩

/-- The dual of a coherent system is coherent. -/
theorem isCoherent_dual {W : Finset (Finset ι)} (hW : IsCoherent W) :
    IsCoherent (dual W) := by
  rw [isCoherent_iff]
  refine ⟨isUpperSet_dual hW.isUpperSet, fun i ↦ ?_⟩
  obtain ⟨s, his, hsW, hisW⟩ := hW.exists_notMem_insert_mem i
  refine ⟨(insert i s)ᶜ, by simp, by simpa using hisW, ?_⟩
  rw [mem_dual]
  have hcompl : (insert i (insert i s)ᶜ)ᶜ = s := by
    ext j
    by_cases hji : j = i <;> simp [hji, his]
  rwa [hcompl]

/-- A system is coherent exactly when its dual is. -/
theorem isCoherent_dual_iff {W : Finset (Finset ι)} :
    IsCoherent (dual W) ↔ IsCoherent W :=
  ⟨fun h ↦ by simpa only [dual_dual] using isCoherent_dual h, isCoherent_dual⟩

/-- The reliability of the complementary family `Wᶜ` is `1 - reliability W p`. -/
theorem reliability_compl (W : Finset (Finset ι)) (p : ι → ℝ) :
    reliability Wᶜ p = 1 - reliability W p := by
  have hsum : reliability W p + reliability Wᶜ p = 1 := by
    rw [reliability_def, reliability_def, Finset.sum_add_sum_compl, ← reliability_def,
      reliability_univ]
  linarith

/-- Duality for the reliability function: `reliability (dual W) p = 1 - reliability W (1 - p)`,
for every family `W` and every real vector `p`. -/
theorem reliability_dual (W : Finset (Finset ι)) (p : ι → ℝ) :
    reliability (dual W) p = 1 - reliability W fun i ↦ 1 - p i := by
  rw [← reliability_compl W (fun i ↦ 1 - p i), reliability_def, reliability_def]
  refine Finset.sum_bij (fun s _ ↦ sᶜ) (fun s hs ↦ by simpa using hs)
    (fun s₁ _ s₂ _ h ↦ compl_injective h) (fun u hu ↦ ⟨uᶜ, by simpa using hu, compl_compl u⟩)
    fun s _ ↦ ?_
  rw [compl_compl, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

end Dual

/-! ### Parallel and series systems -/

section ParallelAndSeries

/-- The parallel system on `ι`: it works when at least one component works. -/
def parallelSystem (ι : Type*) [Fintype ι] : Finset (Finset ι) :=
  Finset.univ.filter fun s ↦ s.Nonempty

/-- Unfolding lemma for `parallelSystem`. -/
theorem parallelSystem_def (ι : Type*) [Fintype ι] :
    parallelSystem ι = Finset.univ.filter fun s ↦ s.Nonempty :=
  (rfl)

/-- A set belongs to `parallelSystem ι` exactly when it is nonempty. -/
@[simp]
theorem mem_parallelSystem [Fintype ι] {s : Finset ι} :
    s ∈ parallelSystem ι ↔ s.Nonempty := by
  simp [parallelSystem]

/-- The parallel system is closed upwards. -/
theorem isUpperSet_parallelSystem [Fintype ι] :
    IsUpperSet (parallelSystem ι : Set (Finset ι)) := by
  intro s t hst hs
  exact mem_coe.mpr (mem_parallelSystem.mpr ((mem_parallelSystem.mp (mem_coe.mp hs)).mono hst))

/-- On a nonempty type of components, the parallel system is a monotone system. -/
theorem isMonotoneSystem_parallelSystem [Fintype ι] [Nonempty ι] :
    IsMonotoneSystem (parallelSystem ι) := by
  rw [isMonotoneSystem_iff]
  exact ⟨isUpperSet_parallelSystem, by simp, by simp⟩

/-- The parallel system is coherent. -/
theorem isCoherent_parallelSystem [Fintype ι] [DecidableEq ι] :
    IsCoherent (parallelSystem ι) := by
  rw [isCoherent_iff]
  refine ⟨isUpperSet_parallelSystem, fun i ↦ ⟨∅, by simp, by simp, ?_⟩⟩
  simp

/-- The dual of the parallel system is the series system `{Finset.univ}`. -/
theorem dual_parallelSystem [Fintype ι] [DecidableEq ι] :
    dual (parallelSystem ι) = {Finset.univ} := by
  ext s
  simp [← Finset.ne_empty_iff_nonempty, compl_eq_empty_iff]

/-- The dual of the series system `{Finset.univ}` is the parallel system. -/
theorem dual_singleton_univ [Fintype ι] [DecidableEq ι] :
    dual ({Finset.univ} : Finset (Finset ι)) = parallelSystem ι := by
  rw [← dual_parallelSystem, dual_dual]

/-- The series system `{Finset.univ}` is coherent. -/
private theorem isCoherent_singleton_univ [Fintype ι] [DecidableEq ι] :
    IsCoherent ({Finset.univ} : Finset (Finset ι)) := by
  rw [← dual_parallelSystem]
  exact isCoherent_dual isCoherent_parallelSystem

/-- On a nonempty type of components, the series system `{Finset.univ}` is a monotone system. -/
theorem isMonotoneSystem_singleton_univ [Fintype ι] [Nonempty ι] :
    IsMonotoneSystem ({Finset.univ} : Finset (Finset ι)) := by
  rw [isMonotoneSystem_iff]
  refine ⟨?_, ?_, Finset.mem_singleton_self _⟩
  · intro s t hst hs
    have hsu : s = Finset.univ := Finset.mem_singleton.mp (mem_coe.mp hs)
    exact mem_coe.mpr (Finset.mem_singleton.mpr
      (Finset.eq_univ_of_forall fun i ↦ hst (hsu ▸ mem_univ i)))
  · simp [Finset.univ_nonempty.ne_empty.symm]

/-- The reliability of the series system `{Finset.univ}` is the product of the component
reliabilities. -/
private theorem reliability_singleton_univ [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    reliability ({Finset.univ} : Finset (Finset ι)) p = ∏ i, p i := by
  simp [reliability_def]

/-- The reliability of the parallel system is `1 - ∏ i, (1 - p i)`. -/
theorem reliability_parallelSystem [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    reliability (parallelSystem ι) p = 1 - ∏ i, (1 - p i) := by
  rw [← dual_singleton_univ, reliability_dual, reliability_singleton_univ]

end ParallelAndSeries

/-! ### Minimal paths and minimal cuts -/

section MinimalPathsAndCuts

/-- The minimal path sets of `W`: working sets none of whose proper subsets works. -/
def minimalPaths [DecidableEq ι] (W : Finset (Finset ι)) : Finset (Finset ι) :=
  W.filter fun P ↦ ∀ Q ∈ W, Q ⊆ P → Q = P

/-- Unfolding lemma for `minimalPaths`. -/
theorem minimalPaths_def [DecidableEq ι] (W : Finset (Finset ι)) :
    minimalPaths W = W.filter fun P ↦ ∀ Q ∈ W, Q ⊆ P → Q = P :=
  (rfl)

/-- Characterization of membership in `minimalPaths W`. -/
@[simp]
theorem mem_minimalPaths [DecidableEq ι] {W : Finset (Finset ι)} {P : Finset ι} :
    P ∈ minimalPaths W ↔ P ∈ W ∧ ∀ Q ∈ W, Q ⊆ P → Q = P := by
  simp [minimalPaths]

/-- Every minimal path set is a working set. -/
theorem minimalPaths_subset [DecidableEq ι] (W : Finset (Finset ι)) :
    minimalPaths W ⊆ W :=
  Finset.filter_subset _ W

/-- The empty system has no minimal path sets. -/
@[simp]
theorem minimalPaths_empty [DecidableEq ι] :
    minimalPaths (∅ : Finset (Finset ι)) = ∅ := by
  simp [minimalPaths]

/-- Every working set contains a minimal path set (without requiring `W` to be closed upwards). -/
theorem exists_minimalPath_subset [DecidableEq ι] {W : Finset (Finset ι)} {s : Finset ι}
    (hs : s ∈ W) : ∃ P ∈ minimalPaths W, P ⊆ s := by
  let S : Finset (Finset ι) := W.filter fun Q ↦ Q ⊆ s
  have hS : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, Finset.Subset.rfl⟩⟩
  obtain ⟨P, hPS, hPmin⟩ := Finset.exists_min_image S Finset.card hS
  obtain ⟨hPW, hPs⟩ := Finset.mem_filter.mp hPS
  refine ⟨P, mem_minimalPaths.mpr ⟨hPW, fun Q hQW hQP ↦ ?_⟩, hPs⟩
  have hQS : Q ∈ S := Finset.mem_filter.mpr ⟨hQW, hQP.trans hPs⟩
  exact Finset.eq_of_subset_of_card_le hQP (hPmin Q hQS)

/-- **Path representation.** For a system closed upwards, `s` works exactly when it contains a
minimal path set. -/
theorem mem_iff_exists_minimalPath_subset [DecidableEq ι] {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) {s : Finset ι} :
    s ∈ W ↔ ∃ P ∈ minimalPaths W, P ⊆ s := by
  constructor
  · exact exists_minimalPath_subset
  · rintro ⟨P, hP, hPs⟩
    exact mem_coe.mp (hW hPs (mem_coe.mpr (minimalPaths_subset W hP)))

variable [Fintype ι] [DecidableEq ι]

/-- The minimal cut sets of `W`: the minimal path sets of the dual system `dual W`. -/
def minimalCuts (W : Finset (Finset ι)) : Finset (Finset ι) :=
  minimalPaths (dual W)

/-- Unfolding lemma for `minimalCuts`. -/
theorem minimalCuts_def (W : Finset (Finset ι)) :
    minimalCuts W = minimalPaths (dual W) :=
  (rfl)

/-- Characterization of membership in `minimalCuts W`. -/
theorem mem_minimalCuts {W : Finset (Finset ι)} {K : Finset ι} :
    K ∈ minimalCuts W ↔ Kᶜ ∉ W ∧ ∀ L : Finset ι, Lᶜ ∉ W → L ⊆ K → L = K := by
  simp [minimalCuts]

/-- The minimal cut sets of the dual system are the minimal path sets of the original system. -/
@[simp]
theorem minimalCuts_dual (W : Finset (Finset ι)) : minimalCuts (dual W) = minimalPaths W := by
  rw [minimalCuts_def, dual_dual]

/-- The unique minimal cut set of the empty system is `∅`. -/
@[simp]
theorem minimalCuts_empty : minimalCuts (∅ : Finset (Finset ι)) = {∅} := by
  ext K
  simp only [mem_minimalCuts, Finset.notMem_empty, not_false_eq_true, true_and,
    forall_true_left, Finset.mem_singleton]
  exact ⟨fun h ↦ (h ∅ (Finset.empty_subset K)).symm,
    by rintro rfl L hL; exact Finset.subset_empty.mp hL⟩

/-- The system in which every set works has no minimal cut sets. -/
@[simp]
theorem minimalCuts_univ : minimalCuts (Finset.univ : Finset (Finset ι)) = ∅ := by
  rw [minimalCuts_def, dual_univ, minimalPaths_empty]

/-- The unique minimal path set of the series system `{Finset.univ}` is `Finset.univ`. -/
theorem minimalPaths_singleton_univ :
    minimalPaths ({Finset.univ} : Finset (Finset ι)) = {Finset.univ} := by
  ext P
  simp [eq_comm]

/-- The minimal path sets of the parallel system are the singletons `{i}`. -/
theorem minimalPaths_parallelSystem :
    minimalPaths (parallelSystem ι) = Finset.univ.image fun i : ι ↦ ({i} : Finset ι) := by
  ext P
  simp only [mem_minimalPaths, mem_parallelSystem, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, hmin⟩
    exact ⟨i, hmin {i} ⟨i, Finset.mem_singleton_self i⟩ (singleton_subset_iff.mpr hi)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, Finset.mem_singleton_self i⟩, fun Q ⟨j, hj⟩ hQ ↦ ?_⟩
    have hji : j = i := Finset.mem_singleton.mp (hQ hj)
    exact Finset.Subset.antisymm hQ (singleton_subset_iff.mpr (hji ▸ hj))

/-- The minimal cut sets of the series system `{Finset.univ}` are the singletons `{i}`. -/
theorem minimalCuts_singleton_univ :
    minimalCuts ({Finset.univ} : Finset (Finset ι)) =
      Finset.univ.image fun i : ι ↦ ({i} : Finset ι) := by
  rw [minimalCuts_def, dual_singleton_univ, minimalPaths_parallelSystem]

/-- The unique minimal cut set of the parallel system is `Finset.univ`. -/
theorem minimalCuts_parallelSystem :
    minimalCuts (parallelSystem ι) = {Finset.univ} := by
  rw [minimalCuts_def, dual_parallelSystem, minimalPaths_singleton_univ]

/-- **Cut representation.** For a system closed upwards, `s` works exactly when it meets every
minimal cut set. -/
theorem mem_iff_forall_minimalCut_nonempty_inter {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) {s : Finset ι} :
    s ∈ W ↔ ∀ K ∈ minimalCuts W, (K ∩ s).Nonempty := by
  have hdual : sᶜ ∈ dual W ↔ ∃ K ∈ minimalCuts W, K ⊆ sᶜ :=
    mem_iff_exists_minimalPath_subset (isUpperSet_dual hW)
  have hnot : s ∈ W ↔ ¬ sᶜ ∈ dual W := by simp
  rw [hnot, hdual]
  push Not
  refine forall₂_congr fun K _ ↦ ?_
  rw [Finset.subset_compl_iff_disjoint_right, Finset.disjoint_iff_inter_eq_empty]
  exact Finset.ne_empty_iff_nonempty

end MinimalPathsAndCuts

/-! ### System lifetime -/

section Lifetime

/-- The lifetime of the system `W` when component `i` has lifetime `x i`: the largest over working
sets of the smallest component lifetime in the set. -/
noncomputable def lifetime (W : Finset (Finset ι)) (x : ι → ℝ) : ℝ :=
  ⨆ P : W, ⨅ i : (P : Finset ι), x i

/-- Unfolding lemma for `lifetime`. -/
theorem lifetime_def (W : Finset (Finset ι)) (x : ι → ℝ) :
    lifetime W x = ⨆ P : W, ⨅ i : (P : Finset ι), x i :=
  (rfl)

/-- A finite nonempty infimum in `ℝ` exceeds `t` exactly when every entry exceeds `t`. -/
private theorem lt_ciInf_iff_of_finite {α : Type*} [Finite α] [Nonempty α] {f : α → ℝ} {t : ℝ} :
    t < ⨅ a, f a ↔ ∀ a, t < f a := by
  constructor
  · intro ht a
    exact ht.trans_le (ciInf_le (Set.finite_range f).bddBelow a)
  · intro h
    obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite (f := f)
    exact ha ▸ h a

/-- A finite nonempty supremum in `ℝ` exceeds `t` exactly when some entry exceeds `t`. -/
private theorem lt_ciSup_iff_of_finite {α : Type*} [Finite α] [Nonempty α] {f : α → ℝ} {t : ℝ} :
    t < ⨆ a, f a ↔ ∃ a, t < f a := by
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := f)
    exact ⟨a, ha.symm ▸ ht⟩
  · rintro ⟨a, ha⟩
    exact ha.trans_le (le_ciSup (Set.finite_range f).bddAbove a)

/-- Two real numbers with the same strict lower bounds are equal. -/
private theorem eq_of_forall_lt_iff_lt {a b : ℝ} (h : ∀ t : ℝ, t < a ↔ t < b) : a = b := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ((h t).mp ht).le
  · refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ((h t).mpr ht).le

/-- Every monotone system lives on a nonempty type of components. -/
theorem IsMonotoneSystem.nonempty [Fintype ι] {W : Finset (Finset ι)} (hW : IsMonotoneSystem W) :
    Nonempty ι := by
  have hne : (Finset.univ : Finset ι) ≠ ∅ := fun h ↦ hW.empty_notMem (h ▸ hW.univ_mem)
  obtain ⟨i, _⟩ := Finset.ne_empty_iff_nonempty.mp hne
  exact ⟨i⟩

/-- **Lifetime event identity.** For a monotone system, the system lifetime exceeds `t` exactly
when the set of components alive at `t` is a working set. -/
theorem lt_lifetime_iff_aliveSet_mem [Fintype ι] {W : Finset (Finset ι)} (hW : IsMonotoneSystem W)
    {t : ℝ} {x : ι → ℝ} :
    t < lifetime W x ↔ aliveSet t x ∈ W := by
  have : Nonempty W := ⟨⟨Finset.univ, hW.univ_mem⟩⟩
  have hPne : ∀ P : W, Nonempty (P : Finset ι) := fun P ↦ by
    have hne : (P : Finset ι) ≠ ∅ := fun h ↦ hW.empty_notMem (h ▸ P.prop)
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hne
    exact ⟨⟨i, hi⟩⟩
  rw [lifetime_def, lt_ciSup_iff_of_finite]
  constructor
  · rintro ⟨P, hP⟩
    have : Nonempty (P : Finset ι) := hPne P
    have hall : ∀ i : (P : Finset ι), t < x i := lt_ciInf_iff_of_finite.mp hP
    have hsub : (P : Finset ι) ⊆ aliveSet t x := fun i hi ↦
      mem_aliveSet.mpr (hall ⟨i, hi⟩)
    exact mem_coe.mp (hW.isUpperSet hsub (mem_coe.mpr P.prop))
  · intro halive
    refine ⟨⟨aliveSet t x, halive⟩, ?_⟩
    have : Nonempty (⟨aliveSet t x, halive⟩ : W).val := hPne ⟨aliveSet t x, halive⟩
    exact lt_ciInf_iff_of_finite.mpr fun i ↦ mem_aliveSet.mp i.prop

/-- If the full set works, the system lifetime is at least the infimum of the component
lifetimes. -/
theorem iInf_le_lifetime [Fintype ι] {W : Finset (Finset ι)} (hW : Finset.univ ∈ W) (x : ι → ℝ) :
    (⨅ i, x i) ≤ lifetime W x := by
  rw [lifetime_def, ← (Equiv.subtypeUnivEquiv Finset.mem_univ).iInf_comp (g := x)]
  exact le_ciSup (f := fun P : W ↦ ⨅ i : (P : Finset ι), x i)
    (Set.finite_range _).bddAbove ⟨Finset.univ, hW⟩

/-- If `W` is nonempty and the empty set fails, the system lifetime is at most the supremum of the
component lifetimes. -/
theorem lifetime_le_iSup [Finite ι] {W : Finset (Finset ι)} (hW : W.Nonempty) (h0 : ∅ ∉ W)
    (x : ι → ℝ) :
    lifetime W x ≤ ⨆ i, x i := by
  obtain ⟨P₀, hP₀⟩ := hW
  have : Nonempty W := ⟨⟨P₀, hP₀⟩⟩
  rw [lifetime_def]
  refine ciSup_le fun P ↦ ?_
  have hPne : P.val.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ h0 (h ▸ P.prop)
  obtain ⟨i, hi⟩ := hPne
  exact (ciInf_le (Set.finite_range _).bddBelow (⟨i, hi⟩ : (P : Finset ι))).trans
    (le_ciSup (Set.finite_range x).bddAbove i)

/-- **Path representation of the system lifetime.** Whenever the empty set fails, the system
lifetime equals the supremum over minimal path sets of the minimum component lifetime in the
path. -/
theorem lifetime_eq_lifetime_minimalPaths [DecidableEq ι] {W : Finset (Finset ι)} (h0 : ∅ ∉ W)
    (x : ι → ℝ) :
    lifetime W x = lifetime (minimalPaths W) x := by
  by_cases hW : W.Nonempty
  · obtain ⟨Q₀, hQ₀⟩ := hW
    obtain ⟨P₀, hP₀, _⟩ := exists_minimalPath_subset hQ₀
    have : Nonempty W := ⟨⟨Q₀, hQ₀⟩⟩
    have : Nonempty (minimalPaths W) := ⟨⟨P₀, hP₀⟩⟩
    refine le_antisymm ?_ ?_
    · rw [lifetime_def, lifetime_def]
      refine ciSup_le fun Q ↦ ?_
      obtain ⟨P, hP, hPQ⟩ := exists_minimalPath_subset Q.prop
      have hPne : P.Nonempty :=
        Finset.ne_empty_iff_nonempty.mp fun h ↦ h0 (h ▸ minimalPaths_subset W hP)
      obtain ⟨i₀, hi₀⟩ := hPne
      have : Nonempty P := ⟨⟨i₀, hi₀⟩⟩
      refine le_trans (le_ciInf fun i ↦ ?_)
        (le_ciSup (f := fun R : minimalPaths W ↦ ⨅ j : (R : Finset ι), x j)
          (Set.finite_range _).bddAbove ⟨P, hP⟩)
      exact ciInf_le (Set.finite_range _).bddBelow (⟨i.val, hPQ i.prop⟩ : (Q : Finset ι))
    · rw [lifetime_def, lifetime_def]
      refine ciSup_le fun P ↦ ?_
      exact le_ciSup (f := fun Q : W ↦ ⨅ i : (Q : Finset ι), x i)
        (Set.finite_range _).bddAbove ⟨P.val, minimalPaths_subset W P.prop⟩
  · have hWe : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    subst hWe
    simp only [minimalPaths_empty]

/-- **Cut representation of the system lifetime.** For a system closed upwards in which the empty
set fails, the system lifetime equals the infimum over minimal cut sets of the maximum component
lifetime in the cut. -/
theorem lifetime_eq_iInf_minimalCuts [Fintype ι] [DecidableEq ι] {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) (h0 : ∅ ∉ W) (x : ι → ℝ) :
    lifetime W x = ⨅ K : minimalCuts W, ⨆ i : (K : Finset ι), x i := by
  by_cases hne : W.Nonempty
  · obtain ⟨s, hs⟩ := hne
    have huniv : Finset.univ ∈ W :=
      mem_coe.mp (hW (Finset.subset_univ s) (mem_coe.mpr hs))
    have hM : IsMonotoneSystem W := isMonotoneSystem_iff.mpr ⟨hW, h0, huniv⟩
    have hMd : IsMonotoneSystem (dual W) := isMonotoneSystem_dual hM
    obtain ⟨K₀, hK₀, _⟩ := exists_minimalPath_subset hMd.univ_mem
    have : Nonempty (minimalCuts W) := ⟨⟨K₀, hK₀⟩⟩
    have hKne : ∀ K : minimalCuts W, Nonempty (K : Finset ι) := fun K ↦ by
      have hK0 : (K : Finset ι) ≠ ∅ := fun h ↦
        hMd.empty_notMem (h ▸ minimalPaths_subset (dual W) K.prop)
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hK0
      exact ⟨⟨i, hi⟩⟩
    refine eq_of_forall_lt_iff_lt fun t ↦ ?_
    rw [lt_lifetime_iff_aliveSet_mem hM, mem_iff_forall_minimalCut_nonempty_inter hW,
      lt_ciInf_iff_of_finite]
    constructor
    · intro hall K
      have : Nonempty (K : Finset ι) := hKne K
      obtain ⟨i, hi⟩ := hall K.val K.prop
      obtain ⟨hiK, hia⟩ := Finset.mem_inter.mp hi
      exact lt_ciSup_iff_of_finite.mpr ⟨⟨i, hiK⟩, mem_aliveSet.mp hia⟩
    · intro hall K hK
      have : Nonempty (⟨K, hK⟩ : minimalCuts W).val := hKne ⟨K, hK⟩
      obtain ⟨i, hi⟩ := lt_ciSup_iff_of_finite.mp (hall ⟨K, hK⟩)
      exact ⟨i.val, Finset.mem_inter.mpr ⟨i.prop, mem_aliveSet.mpr hi⟩⟩
  · have hWe : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hWe
    have : IsEmpty (∅ : Finset (Finset ι)) := ⟨fun P ↦ Finset.notMem_empty P.val P.prop⟩
    rw [lifetime_def, Real.iSup_of_isEmpty, minimalCuts_empty]
    have huniq : (⨅ K : ({∅} : Finset (Finset ι)), ⨆ i : (K : Finset ι), x i) =
        ⨆ i : (∅ : Finset ι), x i :=
      ciInf_unique (s := fun K : ({∅} : Finset (Finset ι)) ↦ ⨆ i : (K : Finset ι), x i)
    rw [huniq]
    have : IsEmpty (∅ : Finset ι) := ⟨fun i ↦ Finset.notMem_empty i.val i.prop⟩
    rw [Real.iSup_of_isEmpty]

/-- The lifetime of the series system `{Finset.univ}` is the infimum of the component lifetimes. -/
theorem lifetime_singleton_univ [Fintype ι] (x : ι → ℝ) :
    lifetime ({Finset.univ} : Finset (Finset ι)) x = ⨅ i, x i := by
  rw [lifetime_def]
  have heq : (⨆ P : ({Finset.univ} : Finset (Finset ι)), ⨅ i : (P : Finset ι), x i) =
      ⨅ i : (Finset.univ : Finset ι), x i :=
    ciSup_unique (s := fun P : ({Finset.univ} : Finset (Finset ι)) ↦ ⨅ i : (P : Finset ι), x i)
  rw [heq]
  exact (Equiv.subtypeUnivEquiv Finset.mem_univ).iInf_comp (g := x)

/-- The lifetime of the parallel system is the supremum of the component lifetimes. -/
theorem lifetime_parallelSystem [Fintype ι] (x : ι → ℝ) :
    lifetime (parallelSystem ι) x = ⨆ i, x i := by
  by_cases hne : Nonempty ι
  · refine eq_of_forall_lt_iff_lt fun t ↦ ?_
    rw [lt_lifetime_iff_aliveSet_mem isMonotoneSystem_parallelSystem, mem_parallelSystem,
      lt_ciSup_iff_of_finite]
    simp [Finset.Nonempty]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : IsEmpty (parallelSystem ι) := ⟨fun P ↦ by
      obtain ⟨i, _⟩ := mem_parallelSystem.mp P.prop
      exact IsEmpty.false i⟩
    rw [lifetime_def, Real.iSup_of_isEmpty, Real.iSup_of_isEmpty]

/-- The system lifetime `lifetime W` is measurable for every family `W`. -/
@[fun_prop]
theorem measurable_lifetime (W : Finset (Finset ι)) : Measurable (lifetime W) := by
  refine Measurable.iSup fun P ↦ Measurable.iInf fun i ↦ measurable_pi_apply i.val

/-- With independent component lifetimes of laws `ν i`, the probability that the lifetime of a
monotone system exceeds `t` is the reliability function at the component survival probabilities. -/
theorem measureReal_lifetime_gt [Fintype ι] [DecidableEq ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {W : Finset (Finset ι)} (hW : IsMonotoneSystem W) (t : ℝ) :
    (Measure.pi ν).real {x | t < lifetime W x} =
      reliability W fun i ↦ (ν i).real (Ioi t) := by
  simp_rw [lt_lifetime_iff_aliveSet_mem hW]
  exact measureReal_aliveSet_mem ν W t

/-- The survival function of the pushforward law `(Measure.pi ν).map (lifetime W)` of a monotone
system of independent components equals `reliability W` at the component survival functions. -/
theorem measureReal_map_lifetime_Ioi [Fintype ι] [DecidableEq ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {W : Finset (Finset ι)} (hW : IsMonotoneSystem W) (t : ℝ) :
    ((Measure.pi ν).map (lifetime W)).real (Ioi t) =
      reliability W fun i ↦ (ν i).real (Ioi t) := by
  rw [measureReal_def, Measure.map_apply (measurable_lifetime W) measurableSet_Ioi,
    ← measureReal_def]
  exact measureReal_lifetime_gt ν hW t

/-- For independent component lifetimes on a nonempty finite type, the survival function of the
series system lifetime equals `∏ i, (ν i).real (Ioi t)`. -/
theorem measureReal_map_lifetime_singleton_univ_Ioi [Fintype ι] [Nonempty ι]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (t : ℝ) :
    ((Measure.pi ν).map (lifetime ({Finset.univ} : Finset (Finset ι)))).real (Ioi t) =
      ∏ i, (ν i).real (Ioi t) := by
  classical
  rw [measureReal_map_lifetime_Ioi ν isMonotoneSystem_singleton_univ t, reliability_singleton_univ]

/-- For independent component lifetimes on a nonempty finite type, the survival function of the
parallel system lifetime equals `1 - ∏ i, (1 - (ν i).real (Ioi t))`. -/
theorem measureReal_map_lifetime_parallelSystem_Ioi [Fintype ι] [Nonempty ι]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (t : ℝ) :
    ((Measure.pi ν).map (lifetime (parallelSystem ι))).real (Ioi t) =
      1 - ∏ i, (1 - (ν i).real (Ioi t)) := by
  classical
  rw [measureReal_map_lifetime_Ioi ν isMonotoneSystem_parallelSystem t, reliability_parallelSystem]

/-- If the full set works on a nonempty finite type and every component lifetime is supported on
`[t, ∞)`, then so is the system lifetime. -/
theorem map_lifetime_Iio_eq_zero [Fintype ι] [Nonempty ι] (ν : ι → Measure ℝ)
    [∀ i, SigmaFinite (ν i)] {W : Finset (Finset ι)} (hW : Finset.univ ∈ W) {t : ℝ}
    (hν : ∀ i, ν i (Iio t) = 0) :
    ((Measure.pi ν).map (lifetime W)) (Iio t) = 0 := by
  classical
  rw [Measure.map_apply (measurable_lifetime W) measurableSet_Iio]
  have hsub : lifetime W ⁻¹' Iio t ⊆ ⋃ i : ι, Set.univ.pi (Function.update (fun _ ↦ Set.univ)
      i (Iio t)) := by
    intro x hx
    have hinf : (⨅ i, x i) < t := (iInf_le_lifetime hW x).trans_lt hx
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := x)
    refine Set.mem_iUnion.mpr ⟨i, fun j _ ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      simpa using hi.symm ▸ hinf
    · simp [Function.update_of_ne hji]
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hν i])

end Lifetime

/-! ### Examples and sharpness checks -/

section Examples

/-- The 2-out-of-3 system on `Fin 3` is self-dual, coherent, has the three pairs as its minimal
path sets and minimal cut sets, and has reliability `3 p ^ 2 - 2 p ^ 3` at common component
reliability `p`. -/
example (p : ℝ) :
    let W : Finset (Finset (Fin 3)) := Finset.univ.filter fun s ↦ 2 ≤ s.card
    dual W = W ∧ IsCoherent W ∧
      minimalPaths W = {{0, 1}, {0, 2}, {1, 2}} ∧
      minimalCuts W = {{0, 1}, {0, 2}, {1, 2}} ∧
      reliability W (fun _ ↦ p) = 3 * p ^ 2 - 2 * p ^ 3 := by
  intro W
  have hdual : dual W = W := by decide
  have hpaths : minimalPaths W = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have hcuts : minimalCuts W = {{0, 1}, {0, 2}, {1, 2}} := by
    rw [minimalCuts_def, hdual, hpaths]
  have hcoh : IsCoherent W := by
    rw [isCoherent_iff]
    refine ⟨?_, ?_⟩
    · intro s t hst hs
      exact mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
        (Finset.mem_filter.mp (mem_coe.mp hs)).right.trans (Finset.card_le_card hst)⟩)
    · intro i
      fin_cases i
      · exact ⟨{1}, by decide, by decide, by decide⟩
      · exact ⟨{0}, by decide, by decide, by decide⟩
      · exact ⟨{0}, by decide, by decide, by decide⟩
  have hrel : reliability W (fun _ ↦ p) = 3 * p ^ 2 - 2 * p ^ 3 := by
    have hW : W = {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    have h01 : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide
    have h02 : ({0, 2} : Finset (Fin 3))ᶜ = {1} := by decide
    have h12 : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
    have h012 : ({0, 1, 2} : Finset (Fin 3))ᶜ = ∅ := by decide
    rw [hW, reliability_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, h01, h02, h12, h012]
    simp only [Finset.prod_const]
    have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    have hc012 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
    have hc0 : ({0} : Finset (Fin 3)).card = 1 := by decide
    have hc1 : ({1} : Finset (Fin 3)).card = 1 := by decide
    have hc2 : ({2} : Finset (Fin 3)).card = 1 := by decide
    rw [hc01, hc02, hc12, hc012, hc0, hc1, hc2, Finset.card_empty]
    ring
  exact ⟨hdual, hcoh, hpaths, hcuts, hrel⟩

/-- Sharpness of `IsUpperSet` in `mem_iff_exists_minimalPath_subset` and
`mem_iff_forall_minimalCut_nonempty_inter`: for the non-upper family `W = {∅}` on `Fin 1`,
`{0} ∉ W` even though `∅ ∈ minimalPaths W` with `∅ ⊆ {0}`, and `∅ ∈ W` even though
`∅ ∈ minimalCuts W` misses `∅`. -/
example :
    let W : Finset (Finset (Fin 1)) := {∅}
    ({0} : Finset (Fin 1)) ∉ W ∧ (∃ P ∈ minimalPaths W, P ⊆ ({0} : Finset (Fin 1))) ∧
      (∅ : Finset (Fin 1)) ∈ W ∧ ¬ ∀ K ∈ minimalCuts W, (K ∩ (∅ : Finset (Fin 1))).Nonempty := by
  decide

/-- Sharpness of `IsUpperSet` in `lt_lifetime_iff_aliveSet_mem`: on `Fin 3`, the family
`W = {{0}, Finset.univ}` satisfies `∅ ∉ W` and `Finset.univ ∈ W` (not `IsUpperSet`), and at
`x = (2, 2, 0)` and `t = 1`, `1 < lifetime W x` holds while `aliveSet 1 x = {0, 1} ∉ W`. -/
example :
    let W : Finset (Finset (Fin 3)) := {{0}, Finset.univ}
    let x : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 2
    ∅ ∉ W ∧ Finset.univ ∈ W ∧ (1 : ℝ) < lifetime W x ∧ aliveSet 1 x ∉ W := by
  intro W x
  have h1 : (∅ : Finset (Fin 3)) ∉ W := by decide
  have h2 : Finset.univ ∈ W := by decide
  have hlt : (1 : ℝ) < lifetime W x := by
    have : Nonempty W := ⟨⟨Finset.univ, h2⟩⟩
    rw [lifetime_def, lt_ciSup_iff_of_finite]
    refine ⟨⟨{0}, by decide⟩, ?_⟩
    have : Nonempty ({0} : Finset (Fin 3)) := ⟨⟨0, Finset.mem_singleton_self 0⟩⟩
    rw [lt_ciInf_iff_of_finite]
    intro ⟨i, hi⟩
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    simp [x]
  have halive : aliveSet 1 x = {0, 1} := by
    ext i
    fin_cases i <;> simp [x]
  have hnot : aliveSet 1 x ∉ W := by
    rw [halive]
    decide
  exact ⟨h1, h2, hlt, hnot⟩

/-- Sharpness of `∅ ∉ W` in `lt_lifetime_iff_aliveSet_mem`: on `Fin 1`, `W = Finset.univ` is
closed upwards with `Finset.univ ∈ W`, yet at `x = fun _ ↦ -1` and `t = 1`, `aliveSet 1 x ∈ W`
while `¬ (1 < lifetime W x)`. -/
example :
    let W : Finset (Finset (Fin 1)) := Finset.univ
    let x : Fin 1 → ℝ := fun _ ↦ -1
    IsUpperSet (W : Set (Finset (Fin 1))) ∧ Finset.univ ∈ W ∧
      aliveSet 1 x ∈ W ∧ ¬ ((1 : ℝ) < lifetime W x) := by
  intro W x
  refine ⟨by intro s t _ _; simp [W], by simp [W], by simp [W], ?_⟩
  have : Nonempty W := ⟨⟨Finset.univ, by simp [W]⟩⟩
  rw [lifetime_def, lt_ciSup_iff_of_finite]
  rintro ⟨⟨P, _⟩, hP⟩
  by_cases hPne : P.Nonempty
  · obtain ⟨i, hi⟩ := hPne
    have : Nonempty P := ⟨⟨i, hi⟩⟩
    have := lt_ciInf_iff_of_finite.mp hP ⟨i, hi⟩
    simp [x] at this
    linarith
  · have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPne
    subst hPe
    simp at hP
    linarith

/-- Sharpness of `Finset.univ ∈ W` in `lt_lifetime_iff_aliveSet_mem`: on `Fin 1`, `W = ∅` is
closed upwards with `∅ ∉ W`, yet at `x = fun _ ↦ 0` and `t = -1`, `-1 < lifetime W x` while
`aliveSet (-1) x ∉ W`. -/
example :
    let W : Finset (Finset (Fin 1)) := ∅
    let x : Fin 1 → ℝ := fun _ ↦ 0
    IsUpperSet (W : Set (Finset (Fin 1))) ∧ ∅ ∉ W ∧
      (-1 : ℝ) < lifetime W x ∧ aliveSet (-1) x ∉ W := by
  intro W x
  refine ⟨by intro s t _ hs; simp [W] at hs, by simp [W], ?_, by simp [W]⟩
  have : IsEmpty W := ⟨fun P ↦ Finset.notMem_empty P.val P.prop⟩
  rw [lifetime_def, Real.iSup_of_isEmpty]
  norm_num

/-- Sharpness of `∅ ∉ W` in `lifetime_eq_lifetime_minimalPaths` and `lifetime_eq_iInf_minimalCuts`:
on `Fin 1`, `W = Finset.univ` is closed upwards with `Finset.univ ∈ W`, yet at `x = fun _ ↦ 2`,
`lifetime W x = 2` while both `lifetime (minimalPaths W) x` and the infimum over `minimalCuts W`
equal `0`. -/
example :
    let W : Finset (Finset (Fin 1)) := Finset.univ
    let x : Fin 1 → ℝ := fun _ ↦ 2
    lifetime W x ≠ lifetime (minimalPaths W) x ∧
      lifetime W x ≠ ⨅ K : minimalCuts W, ⨆ i : (K : Finset (Fin 1)), x i := by
  intro W x
  have hge : (2 : ℝ) ≤ lifetime W x := by
    have hinf : (⨅ i : Fin 1, x i) = 2 := by simp [x]
    exact hinf ▸ iInf_le_lifetime (Finset.mem_univ _) x
  have hmp : minimalPaths W = {∅} := by decide
  have hpath0 : lifetime (minimalPaths W) x = 0 := by
    rw [hmp, lifetime_def]
    have huniq : (⨆ P : ({∅} : Finset (Finset (Fin 1))), ⨅ i : (P : Finset (Fin 1)), x i) =
        ⨅ i : (∅ : Finset (Fin 1)), x i :=
      ciSup_unique (s := fun P : ({∅} : Finset (Finset (Fin 1))) ↦
        ⨅ i : (P : Finset (Fin 1)), x i)
    rw [huniq]
    simp
  have hcut0 : (⨅ K : minimalCuts W, ⨆ i : (K : Finset (Fin 1)), x i) = 0 := by
    have hmc : minimalCuts W = ∅ := minimalCuts_univ
    have : IsEmpty (minimalCuts W) := ⟨fun K ↦ by simpa [hmc] using K.prop⟩
    rw [Real.iInf_of_isEmpty]
  exact ⟨by linarith, by linarith⟩

end Examples

end TauCeti.Reliability
