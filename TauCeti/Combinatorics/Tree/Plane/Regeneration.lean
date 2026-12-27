/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Interval.Finset.Basic
import TauCeti.Data.Finset.Max

/-!
# Restarting the height process of a plane forest

After cutting a depth-first exploration at time `i`, the offspring sequence from `i` onward
codes a new forest. Its height at time `k` is the old height at `i + k` above the minimum
since the cut (`TauCeti.restartedForestHeight_eq`). This pathwise identity underlies
regeneration at stopping times in Duquesne and Le Gall, *Random trees, Lévy processes
and spatial branching processes*, Astérisque 281 (2002), Lemma 2.3.5.

If a tree of the forest starts at time `i`, the minimum since the cut is `0`, and the heights from
`i` onward are those of the new forest (`TauCeti.forestHeight_add_of_forall_lt`).
-/

public section

namespace TauCeti

open Finset

/-- The minimum height between two times counts exactly the ancestors of the second
vertex strictly before the first time. -/
theorem inf'_forestHeight_eq_card_ancestorsBefore (x : ℕ → ℕ) {i n : ℕ} (hin : i ≤ n) :
    (Icc i n).inf' (nonempty_Icc.mpr hin) (forestHeight x) =
      (ancestorsBefore x i n).card := by
  -- At the first minimum of the walk no vertex since the cut is a strict ancestor.
  obtain ⟨t, ht, hmin⟩ :=
    exists_lexMin (Icc i n) (nonempty_Icc.mpr hin) (forestWalk x) id
  obtain ⟨hit, htn⟩ := mem_Icc.mp ht
  apply le_antisymm
  · refine (inf'_le _ ht).trans ?_
    rw [forestHeight_eq_card_ancestorsBefore]
    apply card_le_card
    intro j hj
    obtain ⟨hjt, hw⟩ := mem_ancestorsBefore.mp hj
    have hji : j < i := by
      by_contra! hij
      exact hjt.not_ge ((hmin j (mem_Icc.mpr ⟨hij, hjt.le.trans htn⟩)).2 (hw t hjt.le le_rfl))
    exact ancestorsBefore_subset_of_le le_rfl hit
      (fun l htl hln ↦ (hmin l (mem_Icc.mpr ⟨hit.trans htl.le, hln⟩)).1)
      (mem_ancestorsBefore.mpr ⟨hji, hw⟩)
  · refine le_inf' _ _ fun u hu ↦ ?_
    obtain ⟨hiu, hun⟩ := mem_Icc.mp hu
    rw [forestHeight_eq_card_ancestorsBefore]
    exact card_le_card (ancestorsBefore_subset_of_le hiu hin (by intros; omega))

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
  rw [inf'_forestHeight_eq_card_ancestorsBefore x (Nat.le_add_right i k)]
  simp only [ancestorsBefore_def, forestHeight_def, card_filter, sum_range_add,
    Nat.add_sub_cancel_left]
  refine sum_congr rfl fun j _ ↦ ?_
  have h : (∀ l ∈ Icc (i + j) (i + k), forestWalk x (i + j) ≤ forestWalk x l) ↔
      ∀ l ∈ Icc j k, forestWalk (fun a ↦ x (i + a)) j ≤ forestWalk (fun a ↦ x (i + a)) l := by
    rw [← image_add_left_Icc j k i, forall_mem_image]
    simp only [forestWalk_add, add_le_add_iff_left]
  simp only [h]

@[simp] theorem restartedForestHeight_zero (x : ℕ → ℕ) :
    restartedForestHeight x 0 = forestHeight x := by
  simp [restartedForestHeight_eq]

@[simp] theorem restartedForestHeight_apply_zero (x : ℕ → ℕ) (i : ℕ) :
    restartedForestHeight x i 0 = 0 := by
  simp [restartedForestHeight_eq]

/-- After a cut at time `i`, the height exceeds its value at any intermediate time `i + j` by at
most the height restarted at `i`. -/
theorem forestHeight_add_le_add_restartedForestHeight (x : ℕ → ℕ) (i : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    forestHeight x (i + k) ≤ forestHeight x (i + j) + restartedForestHeight x i k := by
  have h : (Icc i (i + k)).inf' (nonempty_Icc.mpr (Nat.le_add_right i k)) (forestHeight x) ≤
      forestHeight x (i + j) := inf'_le _ (mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [restartedForestHeight_def]
  omega

/-- The restarted height at time `t` after a cut at `i` uses only the offspring numbers
strictly before `i + t`. -/
theorem dependsOn_restartedForestHeight (i t : ℕ) :
    DependsOn (fun x ↦ restartedForestHeight x i t) (Set.Iio (i + t)) := by
  intro x y h
  simp only [restartedForestHeight_eq]
  exact dependsOn_forestHeight t fun j hj ↦ h (i + j) (by simpa using hj)

/-- The restarted height rises by at most one generation per step. -/
theorem restartedForestHeight_succ_le (x : ℕ → ℕ) (i t : ℕ) :
    restartedForestHeight x i (t + 1) ≤ restartedForestHeight x i t + 1 := by
  simpa only [restartedForestHeight_eq] using forestHeight_succ_le _ t

/-- After a cut at `i`, the height at `i + t` exceeds the height at any intermediate time
by at most the restarted height. -/
theorem forestHeight_le_add_restartedForestHeight (x : ℕ → ℕ) {i k t : ℕ} (hik : i ≤ k)
    (hkt : k ≤ i + t) :
    forestHeight x (i + t) ≤ forestHeight x k + restartedForestHeight x i t := by
  rw [restartedForestHeight_def]
  have := inf'_le (forestHeight x) (mem_Icc.mpr ⟨hik, hkt⟩)
  omega

/-- **The height process from the first vertex of a tree on.** If the walk at time `m` is strictly
below its earlier values, the vertex `m` is a root and has no ancestor, so from time `m` on the
heights are those coded by the offspring sequence starting at `m`. -/
theorem forestHeight_add_of_forall_lt {x : ℕ → ℕ} {m : ℕ}
    (h : ∀ j < m, forestWalk x m < forestWalk x j) (k : ℕ) :
    forestHeight x (m + k) = forestHeight (fun j ↦ x (m + j)) k := by
  have hempty : ancestorsBefore x m (m + k) = ∅ :=
    eq_empty_of_forall_notMem fun j hj ↦
      have ⟨hjm, hw⟩ := mem_ancestorsBefore.1 hj
      (h j hjm).not_ge (hw m hjm.le (Nat.le_add_right m k))
  rw [← restartedForestHeight_eq, restartedForestHeight_def,
    inf'_forestHeight_eq_card_ancestorsBefore x (Nat.le_add_right m k), hempty, card_empty,
    Nat.sub_zero]

end TauCeti
