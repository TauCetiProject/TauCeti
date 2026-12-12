/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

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
The path formula used here, `List.lukasiewiczPath_rotate_of_le`, is proved with the general
rotation identities in `TauCeti.Combinatorics.Tree.Plane.Lukasiewicz`.

## References

* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  Exercise 6.1.1, p. 125.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Tree.CycleLemma`. Here the first
  minimum is taken over positive path times `[1, n]` in place of `[0, n)`.
-/

public section

namespace List

/-- The first time in `[1, w.length]` at which the Łukasiewicz path of `w` attains its minimum on
that interval. By convention, this is `1` when `w` is empty. -/
def vervaatIndex (w : List ℕ) : ℕ :=
  ((List.range w.length).argmin fun i ↦ w.lukasiewiczPath (i + 1)).getD 0 + 1

/-- Unfolding `List.vervaatIndex`. -/
theorem vervaatIndex_def (w : List ℕ) :
    w.vervaatIndex =
      ((List.range w.length).argmin fun i ↦ w.lukasiewiczPath (i + 1)).getD 0 + 1 := by
  rw [vervaatIndex]

/-- The empty-word convention for the Vervaat index. -/
@[simp] theorem vervaatIndex_nil : ([] : List ℕ).vervaatIndex = 1 := by
  rw [vervaatIndex_def]
  decide

/-- Every Vervaat index is positive, including the conventional value on the empty word. -/
@[simp] theorem one_le_vervaatIndex (w : List ℕ) : 1 ≤ w.vervaatIndex := by
  simp [vervaatIndex]

/-- For a nonempty word, a time `m` is the Vervaat index exactly when it lies in
`[1, w.length]` and the path at `m` is strictly below its value at each earlier positive
time and no larger than its value at each later time up to `w.length`. -/
theorem vervaatIndex_eq_iff {w : List ℕ} (hw : w ≠ []) {m : ℕ} :
    w.vervaatIndex = m ↔
      1 ≤ m ∧ m ≤ w.length ∧
        (∀ j, 1 ≤ j → j < m → w.lukasiewiczPath m < w.lukasiewiczPath j) ∧
        ∀ j, m ≤ j → j ≤ w.length → w.lukasiewiczPath m ≤ w.lukasiewiczPath j := by
  have hne : (List.range w.length).argmin (fun i ↦ w.lukasiewiczPath (i + 1)) ≠ none := by
    rw [ne_eq, List.argmin_eq_none]
    simpa [List.range_eq_nil, List.length_eq_zero_iff] using hw
  obtain ⟨k, harg⟩ := Option.ne_none_iff_exists'.1 hne
  have hspec := List.argmin_eq_some_iff.1 harg
  have hk : k < w.length := List.mem_range.1 hspec.1
  have hmin : ∀ j, j < w.length →
      w.lukasiewiczPath (k + 1) ≤ w.lukasiewiczPath (j + 1) := by
    intro j hj
    exact hspec.2.1 j (List.mem_range.2 hj)
  have hindex : w.vervaatIndex = k + 1 := by simp [vervaatIndex_def, harg]
  have idx (i : ℕ) (hi : i < w.length) : (List.range w.length).idxOf i = i := by
    simpa only [List.get_eq_getElem, List.getElem_range] using
      List.idxOf_get (List.idxOf_lt_length_iff.mpr (List.mem_range.mpr hi))
  have hbefore : ∀ j, 1 ≤ j → j < k + 1 →
      w.lukasiewiczPath (k + 1) < w.lukasiewiczPath j := by
    intro j hj hjk
    have hle : w.lukasiewiczPath (k + 1) ≤ w.lukasiewiczPath j := by
      simpa only [Nat.sub_add_cancel hj] using hmin (j - 1) (by omega)
    apply lt_of_le_of_ne hle
    intro heq
    have hfirst := hspec.2.2 (j - 1) (List.mem_range.2 (by omega)) (by
      simpa only [Nat.sub_add_cancel hj] using heq.ge)
    rw [idx k hk, idx (j - 1) (by omega)] at hfirst
    omega
  rw [hindex]
  constructor
  · rintro rfl
    refine ⟨by omega, by omega, hbefore, fun j hj hj' ↦ ?_⟩
    have hj₁ : 1 ≤ j := by omega
    simpa only [Nat.sub_add_cancel hj₁] using hmin (j - 1) (by omega)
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

/-- For a nonempty word, the Vervaat index is at most its length. -/
theorem vervaatIndex_le_length {w : List ℕ} (hw : w ≠ []) : w.vervaatIndex ≤ w.length :=
  ((vervaatIndex_eq_iff hw).1 rfl).2.1

/-- Under the sum condition, rotating a word by its Vervaat index codes a tree. At the endpoint
index `w.length`, this rotation is the word itself. -/
theorem isForestCode_one_rotate_vervaatIndex {w : List ℕ} (hsum : w.sum + 1 = w.length) :
    (w.rotate w.vervaatIndex).IsForestCode 1 := by
  have hw : w ≠ [] := by rintro rfl; simp at hsum
  have hmn := vervaatIndex_le_length hw
  obtain ⟨-, -, hlt, hle⟩ := (vervaatIndex_eq_iff hw).1 rfl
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

/-- Under the sum condition `w.sum + 1 = w.length`, the endpoint form of the discrete Vervaat
transform says that a word already codes a tree exactly when its first minimum over positive times
occurs at the endpoint. -/
theorem isForestCode_one_iff_vervaatIndex_eq_length {w : List ℕ}
    (hsum : w.sum + 1 = w.length) :
    w.IsForestCode 1 ↔ w.vervaatIndex = w.length := by
  have hw : w ≠ [] := by rintro rfl; simp at hsum
  have hzero := isForestCode_one_rotate_iff (w := w) hsum (i := 0)
    (List.length_pos_iff.mpr hw)
  rw [rotate_zero] at hzero
  rw [hzero]
  have hm := one_le_vervaatIndex w
  have hmn := vervaatIndex_le_length hw
  rcases Nat.eq_or_lt_of_le hmn with heq | hlt
  · simp [heq]
  · rw [Nat.mod_eq_of_lt hlt]
    omega

end List
