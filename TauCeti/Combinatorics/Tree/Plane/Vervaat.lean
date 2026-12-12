/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import Mathlib.Data.Finset.Max

/-!
# The discrete Vervaat transform

For a word `w` of natural numbers, `List.vervaatIndex w` is the first time in `[1, w.length]` at
which the Łukasiewicz path of `w` attains its minimum on that interval. The exceptional value for
the empty word is `1`. `List.vervaatIndex_eq_iff` characterizes the index by strict inequalities
before it and weak inequalities after it.

If `w.sum + 1 = w.length`, then `List.isForestCode_one_rotate_vervaatIndex` says that rotation by
the Vervaat index codes a tree, and `List.isForestCode_one_rotate_iff` identifies this as the only
such rotation with index below `w.length`. The endpoint index `w.length` normalizes to zero;
`List.isForestCode_one_iff_vervaatIndex_eq_length` characterizes this case without a rotation.
`List.lukasiewiczPath_rotate_of_le` gives the path of a rotation on either side of its wrap.

## References

* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  Exercise 6.1.1, p. 125.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Tree.CycleLemma`. The rotation
  formula adapts `BGW.sum_take_rotate` to degree words. Here the first minimum is taken
  over positive path times `[1, n]` in place of `[0, n)`.
-/

public section

namespace List

/-- The first time in `[1, w.length]` at which the Łukasiewicz path of `w` attains its minimum on
that interval. By convention, this is `1` when `w` is empty. -/
def vervaatIndex (w : List ℕ) : ℕ :=
  ((List.range w.length).find? fun i : ℕ ↦
    decide (∀ j : ℕ, j < w.length → w.lukasiewiczPath (i + 1) ≤ w.lukasiewiczPath (j + 1))).getD
      0 + 1

/-- Unfolding `List.vervaatIndex`. -/
theorem vervaatIndex_def (w : List ℕ) :
    w.vervaatIndex =
      ((List.range w.length).find? fun i : ℕ ↦
        decide (∀ j : ℕ, j < w.length →
          w.lukasiewiczPath (i + 1) ≤ w.lukasiewiczPath (j + 1))).getD 0 + 1 := by
  rw [vervaatIndex]

/-- The empty-word convention for the Vervaat index. -/
@[simp] theorem vervaatIndex_nil : ([] : List ℕ).vervaatIndex = 1 := by
  rw [vervaatIndex_def]
  decide

private theorem exists_find_vervaat {w : List ℕ} (hw : w ≠ []) :
    ∃ k, k < w.length ∧
      (List.range w.length).find? (fun i : ℕ ↦
        decide (∀ j : ℕ, j < w.length →
          w.lukasiewiczPath (i + 1) ≤ w.lukasiewiczPath (j + 1))) = some k := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.range w.length)
    (fun j ↦ w.lukasiewiczPath (j + 1))
    ⟨0, Finset.mem_range.mpr (List.length_pos_iff.mpr hw)⟩
  have hsome : (((List.range w.length).find? fun i : ℕ ↦
      decide (∀ j : ℕ, j < w.length →
        w.lukasiewiczPath (i + 1) ≤ w.lukasiewiczPath (j + 1)))).isSome :=
    List.find?_isSome.2 ⟨k, List.mem_range.mpr (Finset.mem_range.mp hk), by
      simpa only [decide_eq_true_eq] using
        fun j hj ↦ hmin j (Finset.mem_range.mpr hj)⟩
  obtain ⟨k, hfind⟩ := Option.isSome_iff_exists.1 hsome
  exact ⟨k, Finset.mem_range.mp (List.find?_range_eq_some.1 hfind).2.1, hfind⟩

/-- A time is the Vervaat index exactly when it lies in `[1, w.length]`, the path is strictly
smaller there than at every earlier positive time, and is no larger there than at every later time.
In particular, the endpoint `w.length` is selected exactly when its value is strictly below all
earlier positive-time values. -/
theorem vervaatIndex_eq_iff {w : List ℕ} (hw : w ≠ []) {m : ℕ} :
    w.vervaatIndex = m ↔
      1 ≤ m ∧ m ≤ w.length ∧
        (∀ j, 1 ≤ j → j < m → w.lukasiewiczPath m < w.lukasiewiczPath j) ∧
        ∀ j, m ≤ j → j ≤ w.length → w.lukasiewiczPath m ≤ w.lukasiewiczPath j := by
  obtain ⟨k, hk, hfind⟩ := exists_find_vervaat hw
  have hspec := List.find?_range_eq_some.1 hfind
  have hmin : ∀ j, j < w.length →
      w.lukasiewiczPath (k + 1) ≤ w.lukasiewiczPath (j + 1) := by
    simpa only [decide_eq_true_eq] using hspec.1
  have hindex : w.vervaatIndex = k + 1 := by simp [vervaatIndex_def, hfind]
  have hbefore : ∀ j, 1 ≤ j → j < k + 1 →
      w.lukasiewiczPath (k + 1) < w.lukasiewiczPath j := by
    intro j hj hjk
    have hnot : ¬ ∀ l, l < w.length →
        w.lukasiewiczPath j ≤ w.lukasiewiczPath (l + 1) := by
      intro h
      have hb := hspec.2.2 (j - 1) (by omega)
      simp [Nat.sub_add_cancel hj, decide_eq_true h] at hb
    push Not at hnot
    obtain ⟨l, hl, hjl⟩ := hnot
    exact lt_of_le_of_lt (by simpa using hmin l hl) hjl
  rw [hindex]
  constructor
  · rintro rfl
    refine ⟨by omega, by omega, hbefore, fun j _ hj ↦ ?_⟩
    simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using hmin (j - 1) (by omega)
  · rintro ⟨hm, hmn, hlt, hle⟩
    rcases lt_trichotomy m (k + 1) with hmk | hmk | hmk
    · have ha := hbefore m hm hmk
      have hb := hle (k + 1) hmk.le (by omega)
      omega
    · exact hmk.symm
    · have ha := hlt (k + 1) (by omega) hmk
      have hb := hmin (m - 1) (by omega)
      simp only [Nat.sub_add_cancel hm] at hb
      omega

/-- For `m ≤ w.length` and `k ≤ w.length`, the path of `w.rotate m` is the difference of two
original paths through time `k = w.length - m`; after that wrap it adds the original final value
minus the value at time `m` to the path restarted at time zero. -/
theorem lukasiewiczPath_rotate_of_le {w : List ℕ} {m k : ℕ}
    (hm : m ≤ w.length) (hk : k ≤ w.length) :
    (w.rotate m).lukasiewiczPath k = if k ≤ w.length - m then
      w.lukasiewiczPath (m + k) - w.lukasiewiczPath m
    else w.lukasiewiczPath w.length - w.lukasiewiczPath m +
      w.lukasiewiczPath (k - (w.length - m)) := by
  have hprefix (j : ℕ) :
      w.lukasiewiczPath (m + j) = w.lukasiewiczPath m + (w.drop m).lukasiewiczPath j := by
    have h := lukasiewiczPath_length_add_append (w.take m) (w.drop m) j
    simp only [length_take, min_eq_left hm] at h
    have hpre := lukasiewiczPath_append_of_le_length (u := w.take m) (v := w.drop m)
      (j := m) (by simp [hm])
    rw [← hpre, take_append_drop] at h
    exact h
  have hlen : (w.drop m).length = w.length - m := by simp
  rw [List.rotate_eq_drop_append_take hm]
  split_ifs with h
  · rw [lukasiewiczPath_append_of_le_length (by simp [hlen]; omega), hprefix k]
    omega
  · calc
      (w.drop m ++ w.take m).lukasiewiczPath k =
          (w.drop m ++ w.take m).lukasiewiczPath
            ((w.drop m).length + (k - (w.length - m))) := by congr 1; simp [hlen]; omega
      _ = (w.drop m).lukasiewiczPath (w.drop m).length +
          (w.take m).lukasiewiczPath (k - (w.length - m)) :=
        lukasiewiczPath_length_add_append _ _ _
      _ = _ := by
        have hdrop := hprefix (w.length - m)
        rw [show m + (w.length - m) = w.length by omega] at hdrop
        have htake := lukasiewiczPath_append_of_le_length (u := w.take m) (v := w.drop m)
          (j := k - (w.length - m)) (by simp; omega)
        rw [take_append_drop] at htake
        rw [hlen]
        omega

/-- Under the sum condition, rotating a word by its Vervaat index codes a tree. At the endpoint
index `w.length`, this rotation is the word itself. -/
theorem isForestCode_one_rotate_vervaatIndex {w : List ℕ} (hsum : w.sum + 1 = w.length) :
    (w.rotate w.vervaatIndex).IsForestCode 1 := by
  have hw : w ≠ [] := by rintro rfl; simp at hsum
  obtain ⟨-, hmn, hlt, hle⟩ := (vervaatIndex_eq_iff hw).1 rfl
  have hend : w.lukasiewiczPath w.length = -1 := by
    rw [lukasiewiczPath_length]
    omega
  rw [isForestCode_iff, length_rotate]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [lukasiewiczPath_rotate_of_le hmn hk.le]
    split_ifs with hkm
    · have h := hle (w.vervaatIndex + k) (by omega) (by omega)
      omega
    · have h := hlt (k - (w.length - w.vervaatIndex)) (by omega) (by omega)
      omega
  · have h := lukasiewiczPath_length (w.rotate w.vervaatIndex)
    rw [length_rotate, (rotate_perm w w.vervaatIndex).sum_eq] at h
    omega

/-- **The discrete Vervaat transform.** Under the sum condition, exactly one rotation with index
below `w.length` codes a tree: the rotation by the Vervaat index, normalized modulo the length. -/
theorem isForestCode_one_rotate_iff {w : List ℕ} (hsum : w.sum + 1 = w.length)
    {i : ℕ} (hi : i < w.length) :
    (w.rotate i).IsForestCode 1 ↔ i = w.vervaatIndex % w.length := by
  obtain ⟨j, -, hunique⟩ : ∃! i, i < w.length ∧ (w.rotate i).IsForestCode 1 := by
    simpa only [Finset.mem_filter, Finset.mem_range] using
      Finset.card_eq_one_iff_existsUnique.1 (card_filter_isForestCode_rotate hsum)
  have hmod : w.vervaatIndex % w.length < w.length := Nat.mod_lt _ (by omega)
  have hcode : (w.rotate (w.vervaatIndex % w.length)).IsForestCode 1 := by
    rw [rotate_mod]
    exact isForestCode_one_rotate_vervaatIndex hsum
  constructor
  · exact fun hi' ↦ hunique i ⟨hi, hi'⟩ |>.trans (hunique _ ⟨hmod, hcode⟩).symm
  · rintro rfl
    exact hcode

/-- The endpoint form of the discrete Vervaat transform: a word already codes a tree exactly when
its first minimum over positive times occurs at the endpoint. -/
theorem isForestCode_one_iff_vervaatIndex_eq_length {w : List ℕ}
    (hsum : w.sum + 1 = w.length) :
    w.IsForestCode 1 ↔ w.vervaatIndex = w.length := by
  have hw : w ≠ [] := by rintro rfl; simp at hsum
  have hzero := isForestCode_one_rotate_iff (w := w) hsum (i := 0)
    (List.length_pos_iff.mpr hw)
  rw [rotate_zero] at hzero
  rw [hzero]
  obtain ⟨hm, hmn, -⟩ := (vervaatIndex_eq_iff hw).1 rfl
  rcases Nat.eq_or_lt_of_le hmn with heq | hlt
  · simp [heq]
  · rw [Nat.mod_eq_of_lt hlt]
    omega

end List
