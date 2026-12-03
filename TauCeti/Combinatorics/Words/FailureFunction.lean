/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.Logic.Function.Iterate

/-!
# The failure function of a word

`List.borderLength` takes the finite supremum of the lengths of proper prefixes that
are suffixes. The failure function of `w` is `fun k ↦ (w.take k).borderLength`.
For nonempty `w`, `List.take_suffix_iff_exists_iterate` identifies the proper border
lengths with the values reached after one or more failure links from `w.length`.
This characterization underlies the computation of the Knuth–Morris–Pratt failure table.
`List.hasPeriod_iff_exists_take_suffix` connects these lengths to Mathlib’s
`List.HasPeriod` from `Mathlib.Data.List.PeriodicityLemma`.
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
/-- The border length is the supremum of the lengths of proper prefixes that are suffixes. -/
theorem borderLength_def (w : List α) :
    w.borderLength = ((Finset.range w.length).filter fun i ↦ w.take i <:+ w).sup id := by
  classical
  rfl

/-- The empty word has border length zero. -/
@[simp] theorem borderLength_nil : ([] : List α).borderLength = 0 := by
  classical
  simp [borderLength_def]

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
    simp [hn]

/-- Every proper prefix of `w` that is a suffix has length at most `w.borderLength`. -/
theorem le_borderLength {w : List α} {i : ℕ} (hi : i < w.length) (hs : w.take i <:+ w) :
    i ≤ w.borderLength := by
  classical
  rw [borderLength_def]
  apply Finset.le_sup (f := id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hs⟩

/-- A proper border of `w` has length at most that of its longest border
and is a suffix of that border. -/
theorem take_suffix_take_borderLength {w : List α} {i : ℕ} (hi : i < w.length)
    (hs : w.take i <:+ w) : i ≤ w.borderLength ∧ w.take i <:+ w.take w.borderLength := by
  have hib : i ≤ w.borderLength := le_borderLength hi hs
  have hlen : (w.take i).length ≤ (w.take w.borderLength).length := by
    simpa only [length_take] using min_le_min_right w.length hib
  exact ⟨hib, suffix_of_suffix_length_le hs (take_borderLength_suffix w) hlen⟩

/-- For `j ≤ w.length`, the suffixes of `w.take j` that are also prefixes are obtained
by iterating the failure function on prefix lengths, starting at `j` and allowing zero
iterations. -/
theorem take_suffix_take_iff_exists_iterate (w : List α) {i j : ℕ} (hj : j ≤ w.length) :
    i ≤ j ∧ w.take i <:+ w.take j ↔
      ∃ c : ℕ, (fun k ↦ (w.take k).borderLength)^[c] j = i := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j.eq_zero_or_pos with rfl | hj₀
    · have hzero : (w.take 0).borderLength = 0 := by simp
      have hfix := Function.iterate_fixed (f := fun k ↦ (w.take k).borderLength) hzero
      simp only [hfix]
      exact ⟨fun ⟨hi, _⟩ ↦ ⟨0, (Nat.le_zero.mp hi).symm⟩,
        fun ⟨_, hi⟩ ↦ hi ▸ ⟨le_rfl, suffix_rfl⟩⟩
    let b := (w.take j).borderLength
    have hjlen : (w.take j).length = j := length_take_of_le hj
    have hb : (w.take j).borderLength < j :=
      (borderLength_lt_length (w.take j) (hjlen.symm ▸ hj₀)).trans_le hjlen.le
    have hbs : w.take b <:+ w.take j := by
      simpa only [take_take, min_eq_left hb.le] using take_borderLength_suffix (w.take j)
    have hrec := ih b hb (hb.le.trans hj)
    constructor
    · rintro ⟨hij, his⟩
      rcases hij.eq_or_lt with rfl | hij
      · exact ⟨0, rfl⟩
      have hproper : (w.take j).take i <:+ w.take j := by
        simpa only [take_take, min_eq_left hij.le] using his
      have hib : i ≤ b ∧ w.take i <:+ w.take b := by
        simpa only [take_take, min_eq_left hij.le, min_eq_left hb.le] using
          take_suffix_take_borderLength (hjlen.symm ▸ hij) hproper
      obtain ⟨c, hc⟩ := hrec.mp hib
      exact ⟨c + 1, (Function.iterate_succ_apply _ _ _).trans hc⟩
    · rintro ⟨_ | c, hc⟩
      · exact ((Function.iterate_zero_apply _ _).symm.trans hc) ▸ ⟨le_rfl, suffix_rfl⟩
      obtain ⟨hib, his⟩ := hrec.mpr ⟨c, (Function.iterate_succ_apply _ _ _).symm.trans hc⟩
      exact ⟨hib.trans hb.le, his.trans hbs⟩

/-- The proper borders of a nonempty word `w` are exactly the prefixes whose lengths
are positive iterates of the failure function starting at `w.length`.
For the use of failure links in computing the failure table, see Knuth, Morris and Pratt,
*Fast Pattern Matching in Strings*, §2, pp. 327–328. -/
theorem take_suffix_iff_exists_iterate (w : List α) (hw : 0 < w.length) (i : ℕ) :
    i < w.length ∧ w.take i <:+ w ↔
      ∃ c : ℕ, 0 < c ∧ (fun k ↦ (w.take k).borderLength)^[c] w.length = i := by
  have hfull : w.take w.length = w := take_length
  constructor
  · rintro ⟨hi, hs⟩
    obtain ⟨c, hc⟩ := (take_suffix_take_iff_exists_iterate w le_rfl).mp
      ⟨hi.le, hfull.symm ▸ hs⟩
    refine ⟨c, Nat.pos_of_ne_zero ?_, hc⟩
    rintro rfl
    rw [Function.iterate_zero_apply] at hc
    exact hi.ne hc.symm
  · rintro ⟨c, hc, heq⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
    rw [Function.iterate_succ_apply, hfull] at heq
    have hb : w.borderLength < w.length := borderLength_lt_length w hw
    obtain ⟨hi, hs⟩ := (take_suffix_take_iff_exists_iterate w hb.le).mpr ⟨c, heq⟩
    exact ⟨hi.trans_lt hb, hs.trans (take_borderLength_suffix w)⟩

/-- A positive offset `p` at most the length of `w` is a period exactly when its
complement is the length of a proper prefix of `w` that is also a suffix. -/
theorem hasPeriod_iff_exists_take_suffix (w : List α) {p : ℕ}
    (hp : 0 < p) (hle : p ≤ w.length) :
    w.HasPeriod p ↔ ∃ i < w.length, w.take i <:+ w ∧ p = w.length - i := by
  constructor
  · intro h
    have hprefix : w.drop p <+: w := h.drop_prefix p
    have heq : w.drop p = w.take (w.length - p) := by
      simpa only [length_drop] using prefix_iff_eq_take.mp hprefix
    exact ⟨w.length - p, by omega, heq ▸ drop_suffix p w, by omega⟩
  · rintro ⟨i, hi, hs, rfl⟩
    have heq : w.take i = w.drop (w.length - i) := by
      simpa only [length_take, Nat.min_eq_left hi.le] using suffix_iff_eq_drop.mp hs
    have hprefix : w.drop (w.length - i) <+: w := heq ▸ take_prefix i w
    have happ := (prefix_append_right_inj (w.take (w.length - i))).mpr hprefix
    simpa only [HasPeriod, take_append_drop] using happ

end List
