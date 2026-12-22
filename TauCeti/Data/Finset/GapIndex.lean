/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Sort
public import TauCeti.Order.Fin.Tuple
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Order.Interval.Finset.Basic

/-!
# Gaps in a finite ordered set

A finite set `s` cuts a linear order into `s.card + 1` gaps. The gap of `x`
counts the elements strictly below it, so a cut point belongs to the gap
on its left. The two outside gaps are included, even when empty.

In the increasing enumeration of `s` starting at zero, the cut at position
`i` lies in gap `i`. It lies strictly below `x` exactly when `i` is less
than the gap number of `x`.

When refining a list of ranks, `s.gapSteps q t` retains every original rank
and adds just the candidates from `q` in gap `t`. The separation criterion
`Finset.gapIndex_lt_gapIndex_iff` lets one compare steps from different
gaps through a retained rank.

For a strictly increasing list `e : Fin m → α` and a proof `he : StrictMono e`,
`he.gapIndex x` counts the entries strictly below `x` as an element of `Fin (m + 1)`.
It is monotone (`StrictMono.gapIndex_monotone`). The comparison
`StrictMono.castSucc_lt_gapIndex_iff` says that position `i` precedes this gap exactly
when `e i < x`. In a linear order the gap number increases from `x` to `y` exactly when
some entry lies in `[x, y)` (`StrictMono.gapIndex_lt_gapIndex_iff`).

Given candidates `q`, the intermediate list `he.gapSteps q t` includes the original
entries and fills gap `t`. Its type `TauCeti.IntermediateSteps e` records the enumeration
and the positions of the original entries. There are `he.gapCount q t` new positions,
enumerated by `he.gapInsert q t`. They follow exactly the first `t` retained positions
and together with all retained positions form a shuffle
(`StrictMono.isShuffle_gapSteps_retain_gapInsert`).

If every candidate is already retained, the gap count is zero. If the retained list is
empty, all candidates occur in the unique gap and the count is `q.card`.

For example, retaining 2 and 4 and filling gap 1 with candidates 1 through 5 gives
the list 2, 3, 4. The retained positions are 0 and 2. The new position is 1.
The two existence criteria `StrictMono.exists_gapSteps_entries_eq_iff` and
`StrictMono.exists_gapSteps_entries_gapInsert_eq_iff` identify respectively all entries
and the new entries in a given intermediate list. For `x ≤ y` in distinct gaps,
`StrictMono.exists_le_apply_lt_of_gapIndex_ne` finds a retained entry in `[x, y)`.

For a decreasing rank function `r`, the shifted ranks `he.gapRanks q t r` subtract
the next retained rank, or zero in the final gap. Given an upper bound on the
candidate ranks, the difference of the neighboring ranks bounds the shifted ranks
(`StrictMono.gapRanks_le_sub`). Strict decrease is preserved.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians
(`Grassmannians.Refinement.GapIndex`, `Enumeration`, `OrderedGaps` and `OrderedGap`).
For the application to flag refinements, compare Qingyuan Jiang, *Derived Grassmannians and
derived Schur functors* (arXiv:2212.10488v3), Lemma 4.33 and Corollaries 4.34–4.35.
The ordering here refers to positions in the list, independently of the rank convention.
-/

public section

namespace Finset

variable {α : Type*}

section Counting

variable [LT α] [DecidableLT α]

/-- The position of `x` among the gaps of `s`, starting with gap zero. -/
def gapIndex (s : Finset α) (x : α) : Fin (s.card + 1) :=
  ⟨(s.filter (· < x)).card, Nat.lt_succ_of_le (card_filter_le _ _)⟩

/-- Count the cuts strictly below `x` to compute its gap number. -/
theorem val_gapIndex (s : Finset α) (x : α) :
    (s.gapIndex x).val = (s.filter (· < x)).card :=
  (rfl)

/-- With no cuts every element belongs to gap zero. -/
@[simp] theorem gapIndex_empty (x : α) : (∅ : Finset α).gapIndex x = 0 := by
  -- The empty set has cardinality zero, so its gap indices lie in Fin 1.
  exact Fin.eq_zero _

variable [DecidableEq α]

/-- Erasing a cut decreases the gap number exactly when the cut was counted. -/
@[simp] theorem val_gapIndex_erase (s : Finset α) (x y : α) :
    ((s.erase y).gapIndex x).val =
      if y ∈ s ∧ y < x then (s.gapIndex x).val - 1 else (s.gapIndex x).val := by
  simp only [val_gapIndex, filter_erase, card_erase_eq_ite, mem_filter]

/-- Keep the cuts of `s` and add the candidates from `q` lying in gap `t`. -/
def gapSteps (s q : Finset α) (t : Fin (s.card + 1)) : Finset α :=
  s ∪ q.filter (fun x ↦ s.gapIndex x = t)

@[simp, grind =] theorem mem_gapSteps {s q : Finset α} {t : Fin (s.card + 1)} {x : α} :
    x ∈ s.gapSteps q t ↔ x ∈ s ∨ x ∈ q ∧ s.gapIndex x = t := by
  simp only [gapSteps, mem_union, mem_filter]

/-- With no retained cuts, the unique gap admits the entire candidate set. -/
@[simp] theorem gapSteps_empty (q : Finset α) (t : Fin ((∅ : Finset α).card + 1)) :
    (∅ : Finset α).gapSteps q t = q := by
  ext x
  -- As in `gapIndex_empty`, the index type is Fin 1.
  have ht : t = 0 := Fin.eq_zero _
  simp only [mem_gapSteps, notMem_empty, false_or, gapIndex_empty, ht, and_true]

@[simp] theorem subset_gapSteps (s q : Finset α) (t : Fin (s.card + 1)) :
    s ⊆ s.gapSteps q t := by
  unfold gapSteps
  exact subset_union_left

@[simp] theorem gapSteps_subset_iff {s q : Finset α} {t : Fin (s.card + 1)} :
    s.gapSteps q t ⊆ q ↔ s ⊆ q := by
  unfold gapSteps
  exact ⟨union_subset_left, fun h ↦ union_subset h (filter_subset _ _)⟩

end Counting

/-- Moving to the right never decreases the gap number. -/
theorem gapIndex_monotone [Preorder α] [DecidableLT α] (s : Finset α) :
    Monotone s.gapIndex := by
  intro x y hxy
  rw [Fin.le_def, val_gapIndex, val_gapIndex]
  exact card_le_card (monotone_filter_right s fun _ _ hx ↦ hx.trans_le hxy)

variable [LinearOrder α]

/-- The gap number increases exactly when one passes a cut in `[x, y)`. -/
theorem gapIndex_lt_gapIndex_iff {s : Finset α} {x y : α} :
    s.gapIndex x < s.gapIndex y ↔ ∃ z ∈ s, x ≤ z ∧ z < y := by
  constructor
  · intro h
    rw [Fin.lt_def, val_gapIndex, val_gapIndex] at h
    obtain ⟨z, hz, hn⟩ := exists_mem_notMem_of_card_lt_card h
    obtain ⟨hs, hy⟩ := mem_filter.mp hz
    exact ⟨z, hs, le_of_not_gt fun hx ↦ hn (mem_filter.mpr ⟨hs, hx⟩), hy⟩
  rintro ⟨z, hs, hx, hy⟩
  refine (s.gapIndex_monotone (hx.trans hy.le)).lt_of_ne fun he ↦ ?_
  rw [Fin.ext_iff, val_gapIndex, val_gapIndex] at he
  exact s.Ico_subset_compl_of_card_filter_lt_eq he ⟨hx, hy⟩ hs

/-- The cut at position `i` belongs to gap `i`. -/
@[simp] theorem gapIndex_orderEmbOfFin (s : Finset α) {k : ℕ} (h : s.card = k)
    (i : Fin k) : s.gapIndex (s.orderEmbOfFin h i) = (i.cast h.symm).castSucc := by
  apply Fin.ext
  rw [val_gapIndex, Fin.val_castSucc, Fin.val_cast, card_filter_lt_orderEmbOfFin]

/-- An enumerated cut precedes `x` exactly when its index precedes the gap of `x`. -/
theorem orderEmbOfFin_lt_iff_lt_gapIndex (s : Finset α) {k : ℕ} (h : s.card = k)
    (i : Fin k) (x : α) :
    s.orderEmbOfFin h i < x ↔ i.val < (s.gapIndex x).val := by
  rw [val_gapIndex]
  exact (s.lt_card_filter_iff_apply_orderEmbOfFin_of_imp h i (· < x)
    (fun _ _ h h' ↦ h.trans_lt h')).symm

/-- For the full set of cuts in `Fin n`, the gap number of `i` is `i.val`. -/
@[simp] theorem val_gapIndex_univ {n : ℕ} (i : Fin n) :
    (univ.gapIndex i).val = i.val := by
  rw [val_gapIndex, filter_gt_eq_Iio, Fin.card_Iio]

end Finset

open Finset

namespace StrictMono

variable {α : Type*} {m : ℕ}

section Counting

variable [Preorder α] [DecidableLT α] {e : Fin m → α} (he : StrictMono e)

/-- The gap containing `x`, numbered from zero in the original list's indexing. -/
def gapIndex (x : α) : Fin (m + 1) :=
  ((univ.map ⟨e, he.injective⟩).gapIndex x).cast (by rw [card_map, card_fin])

/-- The gap number counts the distinct entries strictly below `x`. -/
theorem val_gapIndex (x : α) :
    (he.gapIndex x).val = (univ.filter fun i ↦ e i < x).card := by
  simp only [gapIndex, Fin.val_cast, Finset.val_gapIndex, filter_map, card_map,
    Function.Embedding.coeFn_mk, Function.comp_def]

/-- A position precedes the gap of `x` exactly when its entry is less than `x`. -/
@[simp] theorem castSucc_lt_gapIndex_iff (i : Fin m) (x : α) :
    i.castSucc < he.gapIndex x ↔ e i < x := by
  rw [Fin.lt_def, Fin.val_castSucc, val_gapIndex]
  exact Tuple.lt_card_lt_iff_apply_lt_of_monotone he.monotone

/-- Moving to the right never decreases the gap number of the tuple. -/
theorem gapIndex_monotone : Monotone he.gapIndex := by
  intro x y hxy
  rw [gapIndex, gapIndex, Fin.cast_le_cast]
  exact Finset.gapIndex_monotone _ hxy

/-- The gap of the original entry at position `i` has number `i`. -/
@[simp] theorem gapIndex_apply (i : Fin m) : he.gapIndex (e i) = i.castSucc := by
  apply Fin.ext
  simp only [val_gapIndex, he.lt_iff_lt, filter_gt_eq_Iio, Fin.card_Iio, Fin.val_castSucc]

-- Keep the more specific rule for an insertion in a named gap ahead of this one.
/-- The gap index of every point is zero when the original list is empty. -/
@[simp low] theorem gapIndex_fin_zero {e : Fin 0 → α} (he : StrictMono e) (x : α) :
    he.gapIndex x = 0 :=
  Fin.eq_zero _

variable [DecidableEq α]

private theorem val_gapIndex_image (x : α) :
    ((univ.image e).gapIndex x).val = (he.gapIndex x).val := by
  rw [gapIndex, Fin.val_cast, map_eq_image, Function.Embedding.coeFn_mk]

variable (q : Finset α) (t : Fin (m + 1))

private abbrev gapEntries :=
  (univ.image e).gapSteps q (t.cast (by rw [card_image_of_injective _ he.injective, card_fin]))

/-- The number of candidates in the gap that are not original entries. -/
def gapCount : ℕ := (he.gapEntries q t \ univ.image e).card

private theorem mem_gapEntries_sdiff {x : α} :
    x ∈ he.gapEntries q t \ univ.image e ↔ x ∈ q ∧ x ∉ univ.image e ∧ he.gapIndex x = t := by
  simp only [gapEntries, mem_sdiff, mem_gapSteps, Fin.ext_iff, Fin.val_cast,
    he.val_gapIndex_image]
  grind

/-- The gap count is the size of the subset of `q` in gap `t` outside the original list. -/
theorem gapCount_eq_card_filter :
    he.gapCount q t = (q.filter fun x ↦ x ∉ univ.image e ∧ he.gapIndex x = t).card := by
  rw [gapCount]
  congr 1
  ext x
  rw [mem_gapEntries_sdiff, mem_filter]

/-- If every candidate is an original entry, the number of new entries in any gap is zero. -/
@[simp] theorem gapCount_eq_zero_of_subset {q : Finset α} (hq : q ⊆ univ.image e) :
    he.gapCount q t = 0 := by
  rw [he.gapCount_eq_card_filter, card_filter_eq_zero_iff]
  exact fun _ hx h ↦ h.1 (hq hx)

/-- With no original entries, the single gap has as many new entries as there are candidates. -/
@[simp] theorem gapCount_fin_zero {e : Fin 0 → α} (he : StrictMono e) (q : Finset α)
    (t : Fin 1) : he.gapCount q t = q.card := by
  rw [he.gapCount_eq_card_filter]
  simp [Fin.eq_zero]

end Counting

variable [LinearOrder α] {e : Fin m → α} (he : StrictMono e)

/-- The gap number increases exactly when an original entry lies in `[x, y)`. -/
theorem gapIndex_lt_gapIndex_iff {x y : α} :
    he.gapIndex x < he.gapIndex y ↔ ∃ i, x ≤ e i ∧ e i < y := by
  rw [gapIndex, gapIndex, Fin.cast_lt_cast, Finset.gapIndex_lt_gapIndex_iff]
  simp only [map_eq_image, Function.Embedding.coeFn_mk, exists_mem_image, mem_univ, true_and]

/-- Two ordered entries in distinct gaps are separated by an original entry. -/
theorem exists_le_apply_lt_of_gapIndex_ne {x y : α} (hxy : x ≤ y)
    (h : he.gapIndex x ≠ he.gapIndex y) : ∃ i, x ≤ e i ∧ e i < y :=
  he.gapIndex_lt_gapIndex_iff.mp ((he.gapIndex_monotone hxy).lt_of_ne h)

variable (q : Finset α) (t : Fin (m + 1))

/-- The intermediate list obtained by adding all candidates in gap `t` to `e`. -/
def gapSteps : TauCeti.IntermediateSteps e where
  length := (he.gapEntries q t).card
  entries := (he.gapEntries q t).orderEmbOfFin rfl
  retain := orderEmbOfFinSubset (subset_gapSteps (univ.image e) q _)
    (by rw [card_image_of_injective _ he.injective, card_fin]) rfl
  entries_mono := (orderEmbOfFin _ rfl).monotone
  retain_mono := (orderEmbOfFinSubset _ _ _).monotone
  entries_comp_retain := by
    rw [orderEmbOfFin_comp_orderEmbOfFinSubset]
    exact (orderEmbOfFin_unique _ (fun i ↦ mem_image_of_mem e (mem_univ i)) he).symm

/-- The intermediate entries are strictly increasing, even if candidates overlap `e`. -/
theorem strictMono_gapSteps_entries : StrictMono (he.gapSteps q t).entries := by
  dsimp only [gapSteps]
  exact (orderEmbOfFin _ rfl).strictMono

/-- The intermediate list contains all original entries and exactly the candidates in gap `t`
among the remaining entries. -/
@[simp] theorem exists_gapSteps_entries_eq_iff {x : α} :
    (∃ i, (he.gapSteps q t).entries i = x) ↔ x ∈ Set.range e ∨ x ∈ q ∧ he.gapIndex x = t := by
  dsimp only [gapSteps, gapEntries]
  rw [← Set.mem_range, range_orderEmbOfFin, mem_coe, mem_gapSteps, mem_image_univ_iff_mem_range]
  simp only [Fin.ext_iff, Fin.val_cast, he.val_gapIndex_image]

/-- Positions of the new entries in the intermediate list, from left to right. -/
def gapInsert : Fin (he.gapCount q t) → Fin (he.gapSteps q t).length :=
  orderEmbOfFinSubset (sdiff_subset (s := he.gapEntries q t) (t := univ.image e)) rfl rfl

/-- The retained and inserted positions form two increasing lists partitioning all positions. -/
theorem isShuffle_gapSteps_retain_gapInsert :
    TauCeti.IsShuffle (he.gapSteps q t).retain (he.gapInsert q t) := by
  dsimp only [gapInsert, gapSteps, gapCount]
  exact isShuffle_orderEmbOfFinSubset _ _ disjoint_sdiff
    (union_sdiff_of_subset (subset_gapSteps _ _ _)).ge _ _ _

/-- The intermediate list has length `m` plus the number of new entries in gap `t`. -/
@[simp] theorem length_gapSteps : (he.gapSteps q t).length = m + he.gapCount q t := by
  dsimp only [gapSteps, gapCount]
  have h := card_sdiff_add_card_eq_card (t := he.gapEntries q t)
    (subset_gapSteps (univ.image e) q _)
  rw [card_image_of_injective _ he.injective, card_fin, add_comm] at h
  exact h.symm

/-- The new entries are exactly the candidates in gap `t` outside the original list. -/
@[simp] theorem exists_gapSteps_entries_gapInsert_eq_iff {x : α} :
    (∃ j, (he.gapSteps q t).entries (he.gapInsert q t j) = x) ↔
      x ∈ q ∧ x ∉ Set.range e ∧ he.gapIndex x = t := by
  dsimp only [gapSteps, gapInsert, gapCount]
  simp only [orderEmbOfFin_orderEmbOfFinSubset]
  rw [← Set.mem_range, range_orderEmbOfFin, mem_coe, mem_gapEntries_sdiff,
    mem_image_univ_iff_mem_range]

/-- All new entries lie in the specified gap. -/
@[simp] theorem gapIndex_gapSteps_entries_gapInsert (j : Fin (he.gapCount q t)) :
    he.gapIndex ((he.gapSteps q t).entries (he.gapInsert q t j)) = t :=
  ((he.exists_gapSteps_entries_gapInsert_eq_iff q t).mp ⟨j, rfl⟩).2.2

/-- A retained position precedes an insertion exactly when its original index is below `t`. -/
@[simp] theorem gapSteps_retain_lt_gapInsert (i : Fin m) (j : Fin (he.gapCount q t)) :
    (he.gapSteps q t).retain i < he.gapInsert q t j ↔ i.val < t.val := by
  rw [← (he.strictMono_gapSteps_entries q t).lt_iff_lt, TauCeti.IntermediateSteps.entries_retain,
    ← he.castSucc_lt_gapIndex_iff, he.gapIndex_gapSteps_entries_gapInsert,
    Fin.lt_def, Fin.val_castSucc]

/-- An insertion precedes a retained position exactly when the retained index is at least `t`. -/
@[simp] theorem gapInsert_lt_gapSteps_retain (j : Fin (he.gapCount q t)) (i : Fin m) :
    he.gapInsert q t j < (he.gapSteps q t).retain i ↔ t.val ≤ i.val := by
  have hne := (he.isShuffle_gapSteps_retain_gapInsert q t).apply_ne i j
  rw [← hne.symm.le_iff_lt, ← not_lt, he.gapSteps_retain_lt_gapInsert, not_lt]

/-- Ranks of the new entries in gap `t`, relative to the next retained rank.
In the last gap the reference rank is zero. -/
def gapRanks (r : α → ℕ) (i : Fin (he.gapCount q t)) : ℕ :=
  r ((he.gapSteps q t).entries (he.gapInsert q t i)) - Fin.snoc (α := fun _ ↦ ℕ) (r ∘ e) 0 t

/-- Compute a shifted rank from the corresponding entry of the intermediate list. -/
theorem gapRanks_apply (r : α → ℕ) (i : Fin (he.gapCount q t)) :
    he.gapRanks q t r i =
      r ((he.gapSteps q t).entries (he.gapInsert q t i)) - Fin.snoc (α := fun _ ↦ ℕ) (r ∘ e) 0 t :=
  (rfl)

variable {r : α → ℕ} {N : ℕ}

/-- Every inserted rank is at least the next retained rank, with zero at the right end. -/
theorem snoc_le_apply_gapSteps_entries_gapInsert (hr : Antitone r)
    (i : Fin (he.gapCount q t)) :
    Fin.snoc (α := fun _ ↦ ℕ) (r ∘ e) 0 t ≤ r ((he.gapSteps q t).entries (he.gapInsert q t i)) := by
  cases t using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact Nat.zero_le _
  | cast j =>
    rw [Fin.snoc_castSucc, Function.comp_apply]
    have h := (he.gapInsert_lt_gapSteps_retain q j.castSucc i j).mpr (by simp)
    have h' := he.strictMono_gapSteps_entries q j.castSucc h
    rw [TauCeti.IntermediateSteps.entries_retain] at h'
    exact hr h'.le

/-- Every inserted rank is at most the preceding retained rank, using the upper
bound `N` on the candidate ranks in the first gap. -/
theorem apply_gapSteps_entries_gapInsert_le_cons (hr : Antitone r) (hN : ∀ x ∈ q, r x ≤ N)
    (i : Fin (he.gapCount q t)) :
    r ((he.gapSteps q t).entries (he.gapInsert q t i)) ≤ Fin.cons (α := fun _ ↦ ℕ) N (r ∘ e) t := by
  cases t using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    exact hN _ ((he.exists_gapSteps_entries_gapInsert_eq_iff q 0).mp ⟨i, rfl⟩).1
  | succ j =>
    rw [Fin.cons_succ, Function.comp_apply]
    have h := (he.gapSteps_retain_lt_gapInsert q j.succ j i).mpr (by simp)
    have h' := he.strictMono_gapSteps_entries q j.succ h
    rw [TauCeti.IntermediateSteps.entries_retain] at h'
    exact hr h'.le

/-- Adding the next retained rank recovers the original rank. -/
@[simp] theorem gapRanks_add_snoc (hr : Antitone r) (i : Fin (he.gapCount q t)) :
    he.gapRanks q t r i + Fin.snoc (α := fun _ ↦ ℕ) (r ∘ e) 0 t =
      r ((he.gapSteps q t).entries (he.gapInsert q t i)) := by
  rw [gapRanks_apply, Nat.sub_add_cancel (he.snoc_le_apply_gapSteps_entries_gapInsert q t hr i)]

/-- Shifted ranks are bounded by the difference of the neighboring ranks, taking
the candidate bound `N` before the first gap and zero after the last. -/
theorem gapRanks_le_sub (hr : Antitone r) (hN : ∀ x ∈ q, r x ≤ N) (i : Fin (he.gapCount q t)) :
    he.gapRanks q t r i ≤
      Fin.cons (α := fun _ ↦ ℕ) N (r ∘ e) t - Fin.snoc (α := fun _ ↦ ℕ) (r ∘ e) 0 t := by
  rw [gapRanks_apply]
  exact Nat.sub_le_sub_right (he.apply_gapSteps_entries_gapInsert_le_cons q t hr hN i) _

/-- Weakly decreasing ranks stay weakly decreasing in every gap. -/
theorem gapRanks_antitone (hr : Antitone r) : Antitone (he.gapRanks q t r) := by
  intro i j hij
  rw [gapRanks_apply, gapRanks_apply]
  exact Nat.sub_le_sub_right (hr ((he.gapSteps q t).entries_mono
    ((he.isShuffle_gapSteps_retain_gapInsert q t).right_strictMono.monotone hij))) _

/-- Strictly decreasing ranks stay strictly decreasing in every gap. -/
theorem gapRanks_strictAnti (hr : StrictAnti r) : StrictAnti (he.gapRanks q t r) := by
  intro i j hij
  apply Nat.lt_of_add_lt_add_right (n := Fin.snoc (α := fun _ ↦ ℕ) (r ∘ e) 0 t)
  rw [he.gapRanks_add_snoc q t hr.antitone, he.gapRanks_add_snoc q t hr.antitone]
  exact hr (he.strictMono_gapSteps_entries q t
    ((he.isShuffle_gapSteps_retain_gapInsert q t).right_strictMono hij))

end StrictMono
