/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import Mathlib.Data.Finset.Max

/-!
# Restarting the height process of a plane forest

After cutting a depth-first exploration at time `i`, the offspring sequence from `i` onward
codes a new forest. Its height at time `k` is the old height at `i + k` above the minimum
since the cut (`TauCeti.restartedForestHeight_eq`). This pathwise identity underlies
regeneration at stopping times in Duquesne and Le Gall, *Random trees, Lévy processes
and spatial branching processes*, Astérisque 281 (2002), Lemma 2.3.5.
-/

public section

namespace TauCeti

open Finset

/-- The minimum height between two times counts exactly the ancestors of the second
vertex strictly before the first time. -/
theorem inf'_forestHeight_eq_card_filter (x : ℕ → ℕ) {i n : ℕ} (hin : i ≤ n) :
    (Icc i n).inf' (nonempty_Icc.mpr hin) (forestHeight x) =
      ((range i).filter fun j ↦ ∀ l ∈ Icc j n, forestWalk x j ≤ forestWalk x l).card := by
  -- At the first minimum of the walk no vertex since the cut is a strict ancestor.
  obtain ⟨m, hm, hmin⟩ := exists_min_image (Icc i n) (forestWalk x) (nonempty_Icc.mpr hin)
  let s := (Icc i n).filter fun j ↦ forestWalk x j = forestWalk x m
  have hs : s.Nonempty := ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  let t := s.min' hs
  obtain ⟨ht, he⟩ := mem_filter.mp (min'_mem s hs)
  have ht' : t ∈ Icc i n := ht
  obtain ⟨hit, htn⟩ := mem_Icc.mp ht'
  apply le_antisymm
  · refine (inf'_le _ ht').trans ?_
    rw [forestHeight_def]
    apply card_le_card
    intro j hj
    obtain ⟨hj, hw⟩ := mem_filter.mp hj
    have hjt := mem_range.mp hj
    have hle := hw t (mem_Icc.mpr ⟨hjt.le, le_rfl⟩)
    rw [he] at hle
    have hji : j < i := by
      by_contra! hij
      have hj' := mem_Icc.mpr ⟨hij, hjt.le.trans htn⟩
      exact hjt.not_ge (min'_le s j (mem_filter.mpr ⟨hj', hle.antisymm (hmin j hj')⟩))
    refine mem_filter.mpr ⟨mem_range.mpr hji, fun l hl ↦ ?_⟩
    obtain ⟨hjl, hln⟩ := mem_Icc.mp hl
    rcases le_total l t with h | h
    · exact hw l (mem_Icc.mpr ⟨hjl, h⟩)
    · exact hle.trans (hmin l (mem_Icc.mpr ⟨hit.trans h, hln⟩))
  · refine le_inf' _ _ fun u hu ↦ ?_
    obtain ⟨hiu, hun⟩ := mem_Icc.mp hu
    rw [forestHeight_def]
    apply card_le_card
    intro j hj
    obtain ⟨hj, hw⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨range_mono hiu hj, fun l hl ↦ hw l (Icc_subset_Icc_right hun hl)⟩

/-- The height above the running minimum since a cut at time `i`. -/
def restartedForestHeight (x : ℕ → ℕ) (i k : ℕ) : ℕ :=
  forestHeight x (i + k) - (Icc i (i + k)).inf' (nonempty_Icc.mpr (Nat.le_add_right i k))
    (forestHeight x)

theorem restartedForestHeight_def (x : ℕ → ℕ) (i k : ℕ) :
    restartedForestHeight x i k = forestHeight x (i + k) -
      (Icc i (i + k)).inf' (nonempty_Icc.mpr (Nat.le_add_right i k)) (forestHeight x) := (rfl)

/-- Restarting gives the entire height path coded by the offspring sequence starting at
`i`, even when the cut falls inside a tree. -/
theorem restartedForestHeight_eq (x : ℕ → ℕ) (i : ℕ) :
    restartedForestHeight x i = forestHeight (fun j ↦ x (i + j)) := by
  funext k
  rw [restartedForestHeight_def]
  rw [inf'_forestHeight_eq_card_filter x (Nat.le_add_right i k)]
  simp only [forestHeight_def, card_filter, sum_range_add, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun j _ ↦ ?_
  have h : (∀ l ∈ Icc (i + j) (i + k), forestWalk x (i + j) ≤ forestWalk x l) ↔
      ∀ l ∈ Icc j k, forestWalk (fun a ↦ x (i + a)) j ≤ forestWalk (fun a ↦ x (i + a)) l := by
    constructor
    · intro hw l hl
      simpa only [forestWalk_add, add_le_add_iff_left] using
        hw (i + l) (by simpa using hl)
    · intro hw l hl
      obtain ⟨hjl, hlk⟩ := mem_Icc.mp hl
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ l)
      simpa only [forestWalk_add, add_le_add_iff_left] using
        hw a (mem_Icc.mpr ⟨by omega, by omega⟩)
  simp only [h]

@[simp] theorem restartedForestHeight_zero (x : ℕ → ℕ) :
    restartedForestHeight x 0 = forestHeight x := by
  simp [restartedForestHeight_eq]

@[simp] theorem restartedForestHeight_apply_zero (x : ℕ → ℕ) (i : ℕ) :
    restartedForestHeight x i 0 = 0 := by
  simp [restartedForestHeight_eq]

end TauCeti
