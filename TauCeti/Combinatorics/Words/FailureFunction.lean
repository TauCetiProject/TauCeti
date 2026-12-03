/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# The failure function of a word

`List.borderLength` takes the finite supremum of the lengths of proper prefixes that
are suffixes. Using `List.suffix_of_suffix_length_le` to compare nested borders,
`List.take_isSuffix_iff_exists_iterate` identifies all proper borders with the
positive iterates of the failure function on prefix lengths.
-/

public section

namespace List

variable {α : Type*}

open scoped Classical in
/-- The length of the longest proper prefix of `w` that is a suffix of `w`,
or zero when `w` is empty. -/
noncomputable def borderLength (w : List α) : ℕ :=
  ((Finset.range w.length).filter fun i ↦ w.take i <:+ w).sup id

open scoped Classical in
 /-- The failure function is the supremum of the lengths of proper prefixes that are
suffixes. -/
@[simp] theorem borderLength_def (w : List α) :
    w.borderLength = ((Finset.range w.length).filter fun i ↦ w.take i <:+ w).sup id := by
  classical
  rfl

/-- On a nonempty word `w`, the longest border is shorter than `w`. -/
theorem borderLength_lt_length (w : List α) (hw : 0 < w.length) : w.borderLength < w.length := by
  classical
  rw [borderLength_def, Finset.sup_lt_iff hw]
  exact fun _ hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp hi).1

/-- The prefix of length `w.borderLength` is a suffix of `w`, even when `w` is empty. -/
theorem take_borderLength_suffix (w : List α) : w.take w.borderLength <:+ w := by
  classical
  by_cases hw : 0 < w.length
  · let s := (Finset.range w.length).filter fun i ↦ w.take i <:+ w
    have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, by simp⟩⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup s hs id
    rw [borderLength_def, hmax]
    exact (Finset.mem_filter.mp hi).2
  · have hn : w = [] := length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hw)
    simp only [hn, take_nil, suffix_rfl]

/-- Every proper prefix of `w` that is a suffix has length at most `w.borderLength`. -/
theorem le_borderLength {w : List α} {i : ℕ} (hi : i < w.length) (hs : w.take i <:+ w) :
    i ≤ w.borderLength := by
  classical
  rw [borderLength_def]
  apply Finset.le_sup (f := id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hs⟩

/-- For `j ≤ w.length`, the suffixes of `w.take j` that are also prefixes are obtained
by iterating the failure function on prefix lengths, starting at `j` and allowing zero
iterations. -/
theorem take_suffix_iff_exists_iterate_of_le (w : List α) {i j : ℕ} (hj : j ≤ w.length) :
    i ≤ j ∧ w.take i <:+ w.take j ↔
      ∃ c : ℕ, (fun k ↦ (w.take k).borderLength)^[c] j = i := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j.eq_zero_or_pos with rfl | hj₀
    · have hzero : (w.take 0).borderLength = 0 := by
        simp only [take_zero, borderLength_def, length_nil, Finset.range_zero,
          Finset.filter_empty, Finset.sup_empty, Nat.bot_eq_zero]
      have hfix := Function.iterate_fixed (f := fun k ↦ (w.take k).borderLength) hzero
      simp only [hfix]
      exact ⟨fun ⟨hi, _⟩ ↦ ⟨0, (Nat.le_zero.mp hi).symm⟩,
        fun ⟨_, hi⟩ ↦ hi ▸ ⟨le_rfl, suffix_rfl⟩⟩
    let b := (w.take j).borderLength
    have hjlen : (w.take j).length = j := length_take_of_le hj
    have hb : b < j := hjlen ▸ borderLength_lt_length (w.take j) (hjlen.symm ▸ hj₀)
    have hbs : w.take b <:+ w.take j := by
      rw [← min_eq_left hb.le, ← take_take]
      exact take_borderLength_suffix (w.take j)
    have hrec := ih b hb (hb.le.trans hj)
    constructor
    · rintro ⟨hij, his⟩
      rcases hij.eq_or_lt with rfl | hij
      · exact ⟨0, rfl⟩
      have hb₁ : i ≤ b := by
        apply le_borderLength (w := w.take j) (hjlen.symm ▸ hij)
        simpa only [take_take, min_eq_left hij.le] using his
      have hlen : (w.take i).length ≤ (w.take b).length := by
        simpa only [length_take] using min_le_min_right w.length hb₁
      obtain ⟨c, hc⟩ := hrec.mp ⟨hb₁, suffix_of_suffix_length_le his hbs hlen⟩
      exact ⟨c + 1, (Function.iterate_succ_apply _ _ _).trans hc⟩
    · rintro ⟨_ | c, hc⟩
      · exact ((Function.iterate_zero_apply _ _).symm.trans hc) ▸ ⟨le_rfl, suffix_rfl⟩
      obtain ⟨hib, his⟩ := hrec.mpr ⟨c, (Function.iterate_succ_apply _ _ _).symm.trans hc⟩
      exact ⟨hib.trans hb.le, his.trans hbs⟩

/-- The proper borders of a nonempty word `w` are exactly the prefixes whose lengths
are positive iterates of the failure function starting at `w.length`
(Erickson, *Algorithms*, §7.6). -/
theorem take_isSuffix_iff_exists_iterate (w : List α) (hw : 0 < w.length) (i : ℕ) :
    i < w.length ∧ w.take i <:+ w ↔
      ∃ c : ℕ, 0 < c ∧ (fun k ↦ (w.take k).borderLength)^[c] w.length = i := by
  have hfull : w.take w.length = w := take_length
  constructor
  · rintro ⟨hi, hs⟩
    obtain ⟨c, hc⟩ := (take_suffix_iff_exists_iterate_of_le w le_rfl).mp
      ⟨hi.le, hfull.symm ▸ hs⟩
    refine ⟨c, Nat.pos_of_ne_zero ?_, hc⟩
    rintro rfl
    rw [Function.iterate_zero_apply] at hc
    exact hi.ne hc.symm
  · rintro ⟨c, hc, heq⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
    rw [Function.iterate_succ_apply, hfull] at heq
    have hb : w.borderLength < w.length := borderLength_lt_length w hw
    obtain ⟨hi, hs⟩ := (take_suffix_iff_exists_iterate_of_le w hb.le).mpr ⟨c, heq⟩
    exact ⟨hi.trans_lt hb, hs.trans (take_borderLength_suffix w)⟩

end List
