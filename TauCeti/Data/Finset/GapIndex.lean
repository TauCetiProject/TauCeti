/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.SuccPred
public import TauCeti.Data.Finset.Sort
public import TauCeti.Order.Fin.Tuple
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Order.Interval.Finset.Basic
import TauCeti.Order.Fin.Basic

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
When `x + 1` is the successor of `x`, the gap number increases from `x` to `x + 1`
exactly when `x` is a cut (`Finset.gapIndex_lt_gapIndex_add_one_iff`).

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

The list `Fin.succAbove i` enumerates every element of `Fin (m + 1)` except `i`. When it is
retained, the only possible new entry is `i`. If `i` is a candidate, gap `i` receives it and all
other gaps are empty (`StrictMono.gapCount_succAbove`). Filling gap `i` then gives the complete list
(`StrictMono.bijective_gapSteps_succAbove_entries`).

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

When `e : Fin m → Fin n` and all elements of `Fin n` are candidates, gap `t` receives the
consecutive elements strictly between its neighboring entries. `StrictMono.gapCount_univ` counts
them and `StrictMono.val_gapSteps_univ_entries_gapInsert` locates each one. Starting from the
complete list of ranks `n, …, 1`, the shifted ranks in a gap with `d` new entries form the complete
list `d, …, 1` (`StrictMono.gapRanks_univ_sub_val`). The neighboring ranks differ by `d + 1`, taking
`n + 1` before the first gap and zero after the last (`StrictMono.gapCount_univ_add_one`). For
example, retain only 1 in `Fin 6`. The gaps receive 0 and 2, 3, 4, 5, with shifted ranks (1) and
(4, 3, 2, 1).

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians
(`Grassmannians.Refinement.GapIndex`, `Enumeration`, `OrderedGaps`, `OrderedGap`
and `GapRanks`).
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

/-- The gap number increases from `x` to `x + 1` exactly when `x` is a cut. -/
@[simp] theorem gapIndex_lt_gapIndex_add_one_iff [Add α] [One α] [SuccAddOrder α] [NoMaxOrder α]
    {s : Finset α} {x : α} : s.gapIndex x < s.gapIndex (x + 1) ↔ x ∈ s := by
  simp only [gapIndex_lt_gapIndex_iff, Order.lt_add_one_iff, ← le_antisymm_iff, exists_eq_right']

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
    (fun _ _ _ _ h h' ↦ h.trans_lt h')).symm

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

section SuccAbove

/-!
### A single omitted position

Adapted from `Grassmannians.Refinement.RelativeSingle` in Richard Eager's formalization.
-/

variable {i : Fin (m + 1)} (he : StrictMono i.succAbove)

/-- The omitted position `i` lies in gap `i` of the remaining positions. -/
@[simp] theorem gapIndex_succAbove_self : he.gapIndex i = i := by
  have h (j : Fin m) : j.castSucc < he.gapIndex i ↔ j.castSucc < i := by
    rw [he.castSucc_lt_gapIndex_iff, Fin.succAbove_lt_iff_castSucc_lt]
  exact Fin.eq_iff_forall_castSucc_lt_and_le.mpr
    ⟨fun j ↦ (h j).mpr, fun j hj ↦ not_lt.mp fun hlt ↦ hj.not_gt ((h j).mp hlt)⟩

variable (s : Finset (Fin (m + 1))) (t : Fin (m + 1))

/-- If only position `i` is omitted, gap `i` has one new entry when `i` is a candidate. There are
no other new entries. -/
theorem gapCount_succAbove : he.gapCount s t = if i ∈ s ∧ t = i then 1 else 0 := by
  have h (x : Fin (m + 1)) : x ∉ univ.image i.succAbove ∧ he.gapIndex x = t ↔ x = i ∧ t = i := by
    rw [Fin.image_succAbove_univ, notMem_compl, mem_singleton]
    refine and_congr_right fun hx ↦ ?_
    rw [hx, he.gapIndex_succAbove_self, eq_comm]
  rw [he.gapCount_eq_card_filter]
  simp only [h]
  by_cases ht : t = i <;> by_cases hi : i ∈ s <;> simp [ht, hi, filter_eq']

/-- Gap `i` receives exactly one new entry when only position `i` is omitted and `i` is a
candidate. -/
@[simp] theorem gapCount_succAbove_self (hi : i ∈ s) : he.gapCount s i = 1 := by
  rw [he.gapCount_succAbove, ite_eq_left ⟨hi, rfl⟩]

/-- When only position `i` is omitted, every new entry in any gap is `i`. -/
@[simp] theorem gapSteps_succAbove_entries_gapInsert (j : Fin (he.gapCount s t)) :
    (he.gapSteps s t).entries (he.gapInsert s t j) = i := by
  simpa using ((he.exists_gapSteps_entries_gapInsert_eq_iff s t).mp ⟨j, rfl⟩).2.1

/-- Filling the gap of the only omitted position `i` from candidates including `i` gives every
position exactly once. -/
theorem bijective_gapSteps_succAbove_entries (hi : i ∈ s) :
    Function.Bijective (he.gapSteps s i).entries := by
  refine ⟨(he.strictMono_gapSteps_entries s i).injective, fun x ↦ ?_⟩
  rw [he.exists_gapSteps_entries_eq_iff, Fin.range_succAbove]
  by_cases h : x = i
  · exact .inr ⟨h ▸ hi, h ▸ he.gapIndex_succAbove_self⟩
  · exact .inl h

end SuccAbove

/-- Ranks of the new entries in gap `t`, relative to the next retained rank.
In the last gap the reference rank is zero. -/
def gapRanks (r : α → ℕ) (i : Fin (he.gapCount q t)) : ℕ :=
  r ((he.gapSteps q t).entries (he.gapInsert q t i)) - Fin.snoc (α := fun _ ↦ ℕ) (r ∘ e) 0 t

/-- Compute a shifted rank from the corresponding entry of the intermediate list. -/
theorem gapRanks_apply (r : α → ℕ) (i : Fin (he.gapCount q t)) :
    he.gapRanks q t r i =
      r ((he.gapSteps q t).entries (he.gapInsert q t i)) - Fin.snoc (α := fun _ ↦ ℕ) (r ∘ e) 0 t :=
  (rfl)

/-- When only position `i` is omitted, the shifted rank of the new entry is the rank at `i`
minus the next retained rank, which is taken to be zero at the right end. -/
@[simp] theorem gapRanks_succAbove {i : Fin (m + 1)} (he : StrictMono i.succAbove)
    (s : Finset (Fin (m + 1))) (t : Fin (m + 1)) (r : Fin (m + 1) → ℕ)
    (j : Fin (he.gapCount s t)) :
    he.gapRanks s t r j = r i - Fin.snoc (α := fun _ ↦ ℕ) (r ∘ i.succAbove) 0 t := by
  rw [gapRanks_apply, gapSteps_succAbove_entries_gapInsert]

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

/-!
### Filling every gap in `Fin n`

Retain an increasing list `e : Fin m → Fin n` and insert all other elements. The elements inserted
in gap `t` form a half-open interval. It starts right after the preceding retained entry, at
`Fin.cons 0 (fun i ↦ (e i).val + 1) t`, and ends before `Fin.snoc (fun i ↦ (e i).val) n t`. That is
the next retained entry, which belongs to gap `t` but is not inserted, or `n` in the last gap.
-/

namespace StrictMono

variable {m n : ℕ} {e : Fin m → Fin n} (he : StrictMono e) (t : Fin (m + 1))

private theorem cons_le_val_iff_le_gapIndex (x : Fin n) :
    Fin.cons (α := fun _ ↦ ℕ) 0 (fun i ↦ (e i).val + 1) t ≤ x.val ↔ t ≤ he.gapIndex x := by
  cases t using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Fin.cons_succ, ← Fin.castSucc_lt_iff_succ_le, he.castSucc_lt_gapIndex_iff, Fin.lt_def,
      Nat.succ_le_iff]

/-- The unretained elements of gap `t` are those from the successor of the preceding retained
entry, or zero, up to but excluding the next retained entry, or `n`. -/
theorem notMem_range_and_gapIndex_eq_iff (x : Fin n) :
    x ∉ Set.range e ∧ he.gapIndex x = t ↔
      Fin.cons (α := fun _ ↦ ℕ) 0 (fun i ↦ (e i).val + 1) t ≤ x.val ∧
        x.val < Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ (e i).val) n t := by
  rw [he.cons_le_val_iff_le_gapIndex]
  cases t using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.last_le_iff]
    refine ⟨fun h ↦ ⟨h.2, x.isLt⟩, fun h ↦ ⟨?_, h.1⟩⟩
    rintro ⟨i, rfl⟩
    exact (Fin.castSucc_lt_last i).ne ((he.gapIndex_apply i).symm.trans h.1)
  | cast i =>
    rw [Fin.snoc_castSucc, ← Fin.lt_def]
    constructor
    · rintro ⟨hx, ht⟩
      have h : ¬ e i < x := by rw [← he.castSucc_lt_gapIndex_iff, ht]; exact lt_irrefl _
      exact ⟨ht.ge, (not_lt.mp h).lt_of_ne fun h ↦ hx ⟨i, h.symm⟩⟩
    · rintro ⟨hl, hu⟩
      have ht : he.gapIndex x = i.castSucc :=
        le_antisymm ((he.gapIndex_monotone hu.le).trans_eq (he.gapIndex_apply i)) hl
      refine ⟨?_, ht⟩
      rintro ⟨j, rfl⟩
      rw [he.gapIndex_apply, Fin.castSucc_inj] at ht
      exact hu.ne (congrArg e ht)

/-- The number of entries inserted in gap `t` is the difference of its bounds: the next retained
entry, or `n` after the last, minus the successor of the preceding one, or zero before the first. -/
theorem gapCount_univ :
    he.gapCount .univ t = Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ (e i).val) n t -
      Fin.cons (α := fun _ ↦ ℕ) 0 (fun i ↦ (e i).val + 1) t := by
  have hn : Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ (e i).val) n t ≤ n :=
    Fin.snoc_le (q := fun _ ↦ n).mpr ⟨fun i ↦ (e i).isLt.le, le_rfl⟩ t
  simp only [he.gapCount_eq_card_filter, mem_image_univ_iff_mem_range,
    he.notMem_range_and_gapIndex_eq_iff t, Fin.card_filter_le_val_lt, min_eq_right hn]

/-- The inserted entries of gap `t` are consecutive, starting right after the preceding
retained entry, or at zero in the first gap. -/
@[simp] theorem val_gapSteps_univ_entries_gapInsert (i : Fin (he.gapCount .univ t)) :
    ((he.gapSteps .univ t).entries (he.gapInsert .univ t i)).val =
      Fin.cons (α := fun _ ↦ ℕ) 0 (fun i ↦ (e i).val + 1) t + i.val := by
  have hf : StrictMono fun i ↦ ((he.gapSteps .univ t).entries (he.gapInsert .univ t i)).val :=
    fun _ _ h ↦ he.strictMono_gapSteps_entries .univ t
      ((he.isShuffle_gapSteps_retain_gapInsert .univ t).right_strictMono h)
  -- An increasing list of the right length with values in an interval enumerates the interval.
  have h := congrFun (orderEmbOfFin_unique ((Nat.card_Ico _ _).trans (he.gapCount_univ t).symm)
    (fun j ↦ mem_Ico.mpr ((he.notMem_range_and_gapIndex_eq_iff t _).mp
      ((he.exists_gapSteps_entries_gapInsert_eq_iff .univ t).mp ⟨j, rfl⟩).2)) hf) i
  simpa only [orderEmbOfFin_apply, Nat.sort_Ico, Fin.getElem_fin, List.getElem_range'_1] using h

/-- The number of entries inserted in gap `t`, the number of elements before them and the rank at
the next retained entry, or zero after the last, add up to `n`. -/
private theorem gapCount_univ_add_cons_add_snoc :
    he.gapCount .univ t + Fin.cons (α := fun _ ↦ ℕ) 0 (fun i ↦ (e i).val + 1) t +
      Fin.snoc (α := fun _ ↦ ℕ) ((fun i : Fin n ↦ n - i.val) ∘ e) 0 t = n := by
  have hn : Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ (e i).val) n t ≤ n :=
    Fin.snoc_le (q := fun _ ↦ n).mpr ⟨fun i ↦ (e i).isLt.le, le_rfl⟩ t
  have hle : Fin.cons (α := fun _ ↦ ℕ) 0 (fun i ↦ (e i).val + 1) t ≤
      Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ (e i).val) n t :=
    Fin.le_snoc.mpr ⟨fun i ↦ (he.cons_le_val_iff_le_gapIndex i.castSucc (e i)).mpr
      (he.gapIndex_apply i).ge, Fin.cons_le (q := fun _ ↦ n).mpr
        ⟨n.zero_le, fun i ↦ (e i).isLt⟩ (Fin.last m)⟩ t
  have hrank : Fin.snoc (α := fun _ ↦ ℕ) ((fun i : Fin n ↦ n - i.val) ∘ e) 0 t =
      n - Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ (e i).val) n t := by
    simpa only [Function.comp_def, Nat.sub_self] using
      (congrFun (Fin.comp_snoc (n - ·) (fun i ↦ (e i).val) n) t).symm
  rw [he.gapCount_univ, hrank]
  omega

/-- Starting from the complete list of ranks `n, …, 1`, the shifted ranks in a gap with `d`
inserted entries again form the complete list `d, …, 1`. -/
@[simp] theorem gapRanks_univ_sub_val :
    he.gapRanks .univ t (fun i ↦ n - i.val) = fun i ↦ he.gapCount .univ t - i.val := by
  funext i
  rw [gapRanks_apply, val_gapSteps_univ_entries_gapInsert]
  have := he.gapCount_univ_add_cons_add_snoc t
  omega

/-- When the whole object has rank `n + 1`, the ranks bounding gap `t` differ by one more than
the number of inserted entries. In particular they differ by one when nothing is inserted. -/
theorem gapCount_univ_add_one :
    he.gapCount .univ t + 1 =
      Fin.cons (α := fun _ ↦ ℕ) (n + 1) ((fun i : Fin n ↦ n - i.val) ∘ e) t -
        Fin.snoc (α := fun _ ↦ ℕ) ((fun i : Fin n ↦ n - i.val) ∘ e) 0 t := by
  have hc : Fin.cons (α := fun _ ↦ ℕ) (n + 1) ((fun i : Fin n ↦ n - i.val) ∘ e) t =
      n + 1 - Fin.cons (α := fun _ ↦ ℕ) 0 (fun i ↦ (e i).val + 1) t := by
    simpa only [Function.comp_def, Nat.sub_zero, Nat.add_sub_add_right] using
      (congrFun (Fin.comp_cons (n + 1 - ·) 0 (fun i ↦ (e i).val + 1)) t).symm
  have := he.gapCount_univ_add_cons_add_snoc t
  omega

end StrictMono
