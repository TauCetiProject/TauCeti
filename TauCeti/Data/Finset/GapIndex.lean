/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Sort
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

Adapted from Richard Eager's `Grassmannians.Refinement.GapIndex`.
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
