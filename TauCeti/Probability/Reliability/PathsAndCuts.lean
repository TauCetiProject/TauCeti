/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Reliability.CoherentSystem
import Mathlib.Order.Minimal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimal path sets and minimal cut sets of a system

This module defines the minimal path sets and minimal cut sets of a family `W : Finset (Finset ι)`
of working sets of components, establishes the path and cut characterizations of membership in a
system closed upwards, and computes minimal paths and cuts for standard systems.

* `minimalPaths W` is the family of working sets none of whose proper subsets is a working set.
* `minimalCuts W` is `minimalPaths (dual W)`, the minimal sets whose failure with all other
  components working makes the system fail.

## Main definitions

* `TauCeti.Reliability.minimalPaths`: the minimal path sets of `W`.
* `TauCeti.Reliability.minimalCuts`: the minimal cut sets of `W`.

## Main statements

* `TauCeti.Reliability.exists_minimalPath_subset`: every working set contains a minimal path set.
* `TauCeti.Reliability.mem_iff_exists_minimalPath_subset`: for `W` closed upwards, `s ∈ W`
  exactly when `s` contains a minimal path set.
* `TauCeti.Reliability.mem_iff_forall_minimalCut_nonempty_inter`: for `W` closed upwards, `s ∈ W`
  exactly when `s` meets every minimal cut set.
* `TauCeti.Reliability.minimalPaths_parallelSystem`,
  `TauCeti.Reliability.minimalCuts_singleton_univ`,
  `TauCeti.Reliability.minimalCuts_parallelSystem`: minimal paths and cuts of the parallel and
  series systems.

## References

* P. Y. Mteza, *Bounds for the reliability of binary coherent systems*, MSc dissertation,
  University of the Witwatersrand, 2013, http://hdl.handle.net/10539/13430:
  Sections 2.2–2.4, equation (2.4).
-/

public section

open Finset

namespace TauCeti.Reliability

variable {ι : Type*}

/-! ### Minimal path sets -/

section MinimalPaths

variable [DecidableEq ι]

/-- The minimal path sets of `W`: working sets none of whose proper subsets works. -/
def minimalPaths (W : Finset (Finset ι)) : Finset (Finset ι) :=
  W.filter fun P ↦ ∀ Q ∈ W, Q ⊆ P → Q = P

/-- Unfolding lemma for `minimalPaths`. -/
theorem minimalPaths_def (W : Finset (Finset ι)) :
    minimalPaths W = W.filter fun P ↦ ∀ Q ∈ W, Q ⊆ P → Q = P :=
  (rfl)

/-- Characterization of membership in `minimalPaths W`. -/
@[simp]
theorem mem_minimalPaths {W : Finset (Finset ι)} {P : Finset ι} :
    P ∈ minimalPaths W ↔ P ∈ W ∧ ∀ Q ∈ W, Q ⊆ P → Q = P := by
  simp [minimalPaths]

/-- Every minimal path set is a working set. -/
theorem minimalPaths_subset (W : Finset (Finset ι)) :
    minimalPaths W ⊆ W :=
  Finset.filter_subset _ W

/-- The empty system has no minimal path sets. -/
@[simp]
theorem minimalPaths_empty : minimalPaths (∅ : Finset (Finset ι)) = ∅ := by
  simp [minimalPaths]

/-- A singleton family `{s}` has `s` as its unique minimal path set. -/
@[simp]
theorem minimalPaths_singleton (s : Finset ι) :
    minimalPaths ({s} : Finset (Finset ι)) = {s} := by
  ext P
  simp only [mem_minimalPaths, Finset.mem_singleton, forall_eq]
  exact ⟨And.left, fun h ↦ ⟨h, fun _ ↦ h.symm⟩⟩

/-- Whenever the empty set works, it is the unique minimal path set. -/
theorem minimalPaths_eq_singleton_empty {W : Finset (Finset ι)} (h0 : ∅ ∈ W) :
    minimalPaths W = {∅} := by
  ext P
  simp only [mem_minimalPaths, Finset.mem_singleton]
  exact ⟨fun ⟨_, hmin⟩ ↦ (hmin ∅ h0 (Finset.empty_subset P)).symm,
    by rintro rfl; exact ⟨h0, fun Q _ hQ ↦ Finset.subset_empty.mp hQ⟩⟩

/-- Taking minimal path sets is idempotent. -/
@[simp]
theorem minimalPaths_minimalPaths (W : Finset (Finset ι)) :
    minimalPaths (minimalPaths W) = minimalPaths W := by
  ext P
  simp only [mem_minimalPaths, and_iff_left_iff_imp]
  exact fun ⟨_, hmin⟩ Q ⟨hQW, _⟩ hQP ↦ hmin Q hQW hQP

/-- Every working set contains a minimal path set (without requiring `W` to be closed upwards). -/
theorem exists_minimalPath_subset {W : Finset (Finset ι)} {s : Finset ι} (hs : s ∈ W) :
    ∃ P ∈ minimalPaths W, P ⊆ s := by
  obtain ⟨P, hPs, hP⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ W) s hs
  exact ⟨P, mem_minimalPaths.mpr ⟨hP.prop, fun Q hQ hQP ↦ (hP.eq_of_ge hQ hQP).symm⟩, hPs⟩

/-- A system has a minimal path set exactly when it is nonempty. -/
@[simp]
theorem minimalPaths_nonempty_iff {W : Finset (Finset ι)} :
    (minimalPaths W).Nonempty ↔ W.Nonempty :=
  ⟨fun ⟨P, hP⟩ ↦ ⟨P, minimalPaths_subset W hP⟩,
    fun ⟨_, hs⟩ ↦ let ⟨P, hP, _⟩ := exists_minimalPath_subset hs; ⟨P, hP⟩⟩

/-- A system has no minimal path sets exactly when it is empty. -/
@[simp]
theorem minimalPaths_eq_empty_iff {W : Finset (Finset ι)} :
    minimalPaths W = ∅ ↔ W = ∅ := by
  rw [← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty, minimalPaths_nonempty_iff]

/-- **Path representation.** For a system closed upwards, `s` works exactly when it contains a
minimal path set. -/
theorem mem_iff_exists_minimalPath_subset {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) {s : Finset ι} :
    s ∈ W ↔ ∃ P ∈ minimalPaths W, P ⊆ s := by
  refine ⟨exists_minimalPath_subset, ?_⟩
  rintro ⟨P, hP, hPs⟩
  exact mem_coe.mp (hW hPs (mem_coe.mpr (minimalPaths_subset W hP)))

end MinimalPaths

/-! ### Minimal cut sets and standard systems -/

section MinimalCuts

variable [Fintype ι] [DecidableEq ι]

/-- The system in which every set works has `∅` as its unique minimal path set. -/
@[simp]
theorem minimalPaths_univ : minimalPaths (Finset.univ : Finset (Finset ι)) = {∅} :=
  minimalPaths_eq_singleton_empty (Finset.mem_univ _)

/-- The minimal cut sets of `W`: the minimal path sets of the dual system `dual W`. -/
def minimalCuts (W : Finset (Finset ι)) : Finset (Finset ι) :=
  minimalPaths (dual W)

/-- Unfolding lemma for `minimalCuts`. -/
theorem minimalCuts_def (W : Finset (Finset ι)) :
    minimalCuts W = minimalPaths (dual W) :=
  (rfl)

/-- Characterization of membership in `minimalCuts W`. -/
@[simp]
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
  rw [minimalCuts_def, dual_empty, minimalPaths_univ]

/-- The system in which every set works has no minimal cut sets. -/
@[simp]
theorem minimalCuts_univ : minimalCuts (Finset.univ : Finset (Finset ι)) = ∅ := by
  rw [minimalCuts_def, dual_univ, minimalPaths_empty]

/-- A system has no minimal cut sets exactly when every set works. -/
@[simp]
theorem minimalCuts_eq_empty_iff {W : Finset (Finset ι)} :
    minimalCuts W = ∅ ↔ W = Finset.univ := by
  rw [minimalCuts_def, minimalPaths_eq_empty_iff]
  exact ⟨fun h ↦ by simpa [h] using (dual_dual W).symm, fun h ↦ by simp [h]⟩

/-- A system has a minimal cut set exactly when not every set works. -/
@[simp]
theorem minimalCuts_nonempty_iff {W : Finset (Finset ι)} :
    (minimalCuts W).Nonempty ↔ W ≠ Finset.univ := by
  rw [← Finset.ne_empty_iff_nonempty, ne_eq, minimalCuts_eq_empty_iff]

/-- The minimal path sets of the parallel system are the singletons `{i}`. -/
@[simp]
theorem minimalPaths_parallelSystem :
    minimalPaths (parallelSystem ι) = Finset.univ.image fun i : ι ↦ ({i} : Finset ι) := by
  ext P
  simp only [mem_minimalPaths, mem_parallelSystem, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, hmin⟩
    exact ⟨i, hmin {i} ⟨i, Finset.mem_singleton_self i⟩ (singleton_subset_iff.mpr hi)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, Finset.mem_singleton_self i⟩, fun Q hQne hQ ↦ ?_⟩
    rcases Finset.subset_singleton_iff.mp hQ with rfl | rfl
    · exact absurd rfl hQne.ne_empty
    · rfl

/-- The minimal cut sets of the series system `{Finset.univ}` are the singletons `{i}`. -/
@[simp]
theorem minimalCuts_singleton_univ :
    minimalCuts ({Finset.univ} : Finset (Finset ι)) =
      Finset.univ.image fun i : ι ↦ ({i} : Finset ι) := by
  rw [minimalCuts_def, dual_singleton_univ, minimalPaths_parallelSystem]

/-- The unique minimal cut set of the parallel system is `Finset.univ`. -/
@[simp]
theorem minimalCuts_parallelSystem :
    minimalCuts (parallelSystem ι) = {Finset.univ} := by
  rw [minimalCuts_def, dual_parallelSystem, minimalPaths_singleton]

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

end MinimalCuts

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
  have hdual : dual W = W := by
    ext s
    rw [mem_dual, Finset.mem_filter, Finset.mem_filter]
    have hcard : sᶜ.card = 3 - s.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hle : s.card ≤ 3 := s.card_le_univ.trans (by simp)
    simp only [Finset.mem_univ, true_and, hcard]
    omega
  have hpaths : minimalPaths W = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have hcuts : minimalCuts W = {{0, 1}, {0, 2}, {1, 2}} := by
    rw [minimalCuts_def, hdual, hpaths]
  have hcoh : IsCoherent W := by
    rw [isCoherent_iff]
    refine ⟨fun s t hst hs ↦ mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
      (Finset.mem_filter.mp (mem_coe.mp hs)).right.trans (Finset.card_le_card hst)⟩), fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨{1}, by decide, by decide, by decide⟩
    · exact ⟨{0}, by decide, by decide, by decide⟩
    · exact ⟨{0}, by decide, by decide, by decide⟩
  have hrel : reliability W (fun _ ↦ p) = 3 * p ^ 2 - 2 * p ^ 3 := by
    have hW : W = {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    rw [hW, reliability_def]
    simp only [Finset.prod_const]
    have h01 : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide
    have h02 : ({0, 2} : Finset (Fin 3))ᶜ = {1} := by decide
    have h12 : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
    have h012 : ({0, 1, 2} : Finset (Fin 3))ᶜ = ∅ := by decide
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, h01, h02, h12, h012]
    norm_num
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
  intro W
  refine ⟨by decide, ⟨∅, by simp [W], Finset.empty_subset _⟩, by simp [W], ?_⟩
  push Not
  refine ⟨∅, ?_, by simp⟩
  rw [mem_minimalCuts]
  refine ⟨by decide, fun L _ hL ↦ Finset.subset_empty.mp hL⟩

end Examples

end TauCeti.Reliability
