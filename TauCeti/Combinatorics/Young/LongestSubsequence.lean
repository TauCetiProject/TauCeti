/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RobinsonSchensted
public import TauCeti.Data.List.SortedSublist

import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Pairwise
import TauCeti.Data.List.TakeDrop

/-!
# Schensted's longest increasing subsequence theorem

The first row of the insertion tableau has the length of a longest weakly increasing
subsequence of the input word. For words without repeated letters, this is also the length
of a longest strictly increasing subsequence, in particular for permutations.

The proof follows the minimal-tail recurrence for first-row insertion: appending `x` can
extend exactly the increasing subsequences whose final letters are at most `x`. It uses
`TauCeti.rowBump` and `TauCeti.robinsonSchensted` from the existing row-insertion development.

The more precise bounded version counts first-row entries at most a given letter. It
characterizes which lengths occur among weakly increasing subsequences bounded by that letter.
Two consequences describe the entries of the first row and the column in which a new letter enters
it. The entry in column `k` is the least letter in which a weakly increasing subsequence of length
`k + 1` can end (`TauCeti.isLeast_getElem_headD_robinsonSchensted_fst`). A letter `x` inserted
after the word `w` enters the first row in the column whose index is the greatest length of a
subsequence of `w` that stays weakly increasing when `x` is appended
(`TauCeti.isGreatest_countP_headD_robinsonSchensted_fst`,
`TauCeti.headD_robinsonSchensted_append_singleton_fst`).

## References

* C. Schensted, *Longest increasing and decreasing subsequences*,
  Canadian Journal of Mathematics 13 (1961), 179–191.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press (1999),
  Proposition 7.23.10, for the entries of the first row.
* C. Defant, *Stanley's Enumerative Combinatorics formalized in Lean 4*, Axiom Math,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0: `headD_insertWord_spec` in
  `EnumerativeCombinatorics/YoungTableau/Schensted.lean` states the description of the entries of
  the first row for words without repeated letters.
-/

public section

namespace TauCeti

open List

variable {α : Type*} [LinearOrder α]

private theorem countP_le_rowBump_iff (x a : α) {row : List α} (hrow : row.SortedLE)
    (n : ℕ) :
    n ≤ ((rowBump x row).1.countP (fun y => y ≤ a)) ↔
      n ≤ row.countP (fun y => y ≤ a) ∨
        (x ≤ a ∧ n ≤ row.countP (fun y => y ≤ x) + 1) := by
  induction row generalizing n with
  | nil =>
    by_cases hxa : x ≤ a
    · simp [hxa]
      omega
    · simp [hxa]
  | cons y row ih =>
    obtain ⟨hhead, htail⟩ := sortedLE_cons.mp hrow
    by_cases hxy : x < y
    · have hxzero : row.countP (fun z => z ≤ x) = 0 := by
        apply countP_eq_zero.mpr
        intro z hz
        simpa using not_le.mpr (hxy.trans_le (hhead z hz))
      rw [rowBump_cons_of_lt row hxy]
      by_cases hya : y ≤ a
      · have hxa := hxy.le.trans hya
        simp only [countP_cons]
        simp [hya, hxa, hxzero, not_le.mpr hxy]
        omega
      · have hazero : row.countP (fun z => z ≤ a) = 0 := by
          apply countP_eq_zero.mpr
          intro z hz
          simpa using not_le.mpr ((lt_of_not_ge hya).trans_le (hhead z hz))
        by_cases hxa : x ≤ a
        · simp [hxzero, hazero, hya, hxa, not_le.mpr hxy]
          omega
        · simp [hxzero, hazero, hya, hxa, not_le.mpr hxy]
    · rw [rowBump_cons_of_le row (not_lt.mp hxy)]
      have hi := ih htail
      by_cases hya : y ≤ a
      · cases n with
        | zero => simp
        | succ n => simpa [hya, not_lt.mp hxy, Nat.succ_le_succ_iff] using hi n
      · have hxa : ¬ x ≤ a := fun h => hya ((not_lt.mp hxy).trans h)
        simpa [hya, hxa] using hi n

/-- There is a weakly increasing subsequence of length `n`, with all letters at most `a`,
exactly when the first row of the insertion tableau has at least `n` entries at most `a`. -/
theorem exists_sortedLE_sublist_length_bounded_iff_le_countP_headD_robinsonSchensted_fst
    (w : List α) (n : ℕ) (a : α) :
    (∃ s, s <+ w ∧ s.SortedLE ∧ s.length = n ∧ ∀ y ∈ s, y ≤ a) ↔
      n ≤ ((robinsonSchensted w).1.headD []).countP (fun y => y ≤ a) := by
  induction w using reverseRecOn generalizing n a with
  | nil => simp [sortedLE_nil, eq_comm]
  | append_singleton w x ih =>
    cases n with
    | zero => simp [sortedLE_nil]
    | succ n =>
      rw [exists_sortedLE_sublist_append_singleton_iff, ih, ih,
        robinsonSchensted_append_singleton, headD_rowInsert,
        countP_le_rowBump_iff x a (isTableauRows_robinsonSchensted_fst w).sortedLE_headD]
      simp only [Nat.add_le_add_iff_right]

/-- Schensted's theorem for words: there is a weakly increasing subsequence of length `n`
exactly when `n` is at most the length of the first row of the insertion tableau. Thus this
length is attained by an increasing subsequence, and bounds the length of every such subsequence. -/
theorem exists_sortedLE_sublist_length_iff_le_length_headD_robinsonSchensted_fst
    (w : List α) (n : ℕ) :
    (∃ s, s <+ w ∧ s.SortedLE ∧ s.length = n) ↔
      n ≤ ((robinsonSchensted w).1.headD []).length := by
  cases n with
  | zero => simp [sortedLE_nil]
  | succ n =>
    constructor
    · rintro ⟨s, hs, hsort, hlen⟩
      have hpos : 0 < s.length := by omega
      have hcount :=
        (exists_sortedLE_sublist_length_bounded_iff_le_countP_headD_robinsonSchensted_fst
          w (n + 1) (s.maximum_of_length_pos hpos)).mp
          ⟨s, hs, hsort, hlen, fun _ hy => le_maximum_of_length_pos_of_mem hy hpos⟩
      exact hcount.trans countP_le_length
    · intro hlen
      have hpos : 0 < ((robinsonSchensted w).1.headD []).length := by omega
      let a := ((robinsonSchensted w).1.headD []).maximum_of_length_pos hpos
      have hcount : ((robinsonSchensted w).1.headD []).countP (fun y => y ≤ a) =
          ((robinsonSchensted w).1.headD []).length := by
        apply countP_eq_length.mpr
        intro y hy
        simpa only [decide_eq_true_eq] using le_maximum_of_length_pos_of_mem hy hpos
      obtain ⟨s, hs, hsort, hslen, _⟩ :=
        (exists_sortedLE_sublist_length_bounded_iff_le_countP_headD_robinsonSchensted_fst
          w (n + 1) a).mpr (hcount ▸ hlen)
      exact ⟨s, hs, hsort, hslen⟩

private theorem sortedLT_iff_sortedLE_of_sublist {s w : List α} (hw : w.Nodup) (hs : s <+ w) :
    s.SortedLT ↔ s.SortedLE := by
  rw [sortedLT_iff_nodup_and_sortedLE, and_iff_right (hw.sublist hs)]

/-- Schensted's theorem for words without repeated letters, including permutation words:
there is a strictly increasing subsequence of length `n` exactly when `n` is at most the
length of the first row of the insertion tableau. -/
theorem exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
    (w : List α) (hw : w.Nodup) (n : ℕ) :
    (∃ s, s <+ w ∧ s.SortedLT ∧ s.length = n) ↔
      n ≤ ((robinsonSchensted w).1.headD []).length := by
  rw [← exists_sortedLE_sublist_length_iff_le_length_headD_robinsonSchensted_fst]
  exact exists_congr fun s => and_congr_right fun hs => and_congr_left' <|
    sortedLT_iff_sortedLE_of_sublist hw hs

/-- **The first row of the insertion tableau**: its entry in column `k` is the least letter in which
a weakly increasing subsequence of length `k + 1` can end. -/
theorem isLeast_getElem_headD_robinsonSchensted_fst (w : List α) (k : ℕ)
    (hk : k < ((robinsonSchensted w).1.headD []).length) :
    IsLeast {a | ∃ s, s <+ w ∧ s.SortedLE ∧ s.length = k + 1 ∧ s.getLast? = some a}
      ((robinsonSchensted w).1.headD [])[k] := by
  have hle (a : α) : (∃ s, s <+ w ∧ s.SortedLE ∧ s.length = k + 1 ∧ ∀ y ∈ s, y ≤ a) ↔
      ((robinsonSchensted w).1.headD [])[k] ≤ a := by
    rw [exists_sortedLE_sublist_length_bounded_iff_le_countP_headD_robinsonSchensted_fst,
      Nat.succ_le_iff, lt_countP_iff_getElem _ hk, decide_eq_true_iff]
    exact (isTableauRows_robinsonSchensted_fst w).sortedLE_headD.pairwise.imp fun hab hb => by
      simpa using hab.trans (by simpa using hb)
  have hlower : ((robinsonSchensted w).1.headD [])[k] ∈ lowerBounds
      {a | ∃ s, s <+ w ∧ s.SortedLE ∧ s.length = k + 1 ∧ s.getLast? = some a} := by
    rintro a ⟨s, hs, hsort, hlen, hlast⟩
    obtain ⟨t, rfl⟩ := getLast?_eq_some_iff.mp hlast
    exact (hle a).mp ⟨_, hs, hsort, hlen, fun y hy => by
      simpa using hsort.pairwise.rel_getLast hy⟩
  obtain ⟨s, hs, hsort, hlen, hbound⟩ := (hle _).mpr le_rfl
  have hne : s ≠ [] := ne_nil_of_length_eq_add_one hlen
  have hmem : s.getLast hne ∈
      {a | ∃ s, s <+ w ∧ s.SortedLE ∧ s.length = k + 1 ∧ s.getLast? = some a} :=
    ⟨s, hs, hsort, hlen, getLast?_eq_some_getLast hne⟩
  exact ⟨(hlower hmem).antisymm (hbound _ (getLast_mem hne)) ▸ hmem, hlower⟩

/-- For a word without repeated letters, the entry of the first row in column `k` is the least
letter in which a strictly increasing subsequence of length `k + 1` can end. -/
theorem isLeast_getElem_headD_robinsonSchensted_fst_of_nodup {w : List α} (hw : w.Nodup) (k : ℕ)
    (hk : k < ((robinsonSchensted w).1.headD []).length) :
    IsLeast {a | ∃ s, s <+ w ∧ s.SortedLT ∧ s.length = k + 1 ∧ s.getLast? = some a}
      ((robinsonSchensted w).1.headD [])[k] := by
  have hset : {a | ∃ s, s <+ w ∧ s.SortedLT ∧ s.length = k + 1 ∧ s.getLast? = some a} =
      {a | ∃ s, s <+ w ∧ s.SortedLE ∧ s.length = k + 1 ∧ s.getLast? = some a} := by
    ext a
    exact exists_congr fun s => and_congr_right fun hs => and_congr_left' <|
      sortedLT_iff_sortedLE_of_sublist hw hs
  rw [hset]
  exact isLeast_getElem_headD_robinsonSchensted_fst w k hk

/-- The number of entries at most `x` in the first row of the insertion tableau of `w` is the
greatest length of a subsequence of `w` that stays weakly increasing when `x` is appended. By
`TauCeti.headD_robinsonSchensted_append_singleton_fst` it is also the column in which `x` enters
the first row, so this column is one less than the length of a longest weakly increasing subsequence
of `w ++ [x]` ending at the last position. -/
theorem isGreatest_countP_headD_robinsonSchensted_fst (w : List α) (x : α) :
    IsGreatest {n | ∃ s, s <+ w ∧ (s ++ [x]).SortedLE ∧ s.length = n}
      (((robinsonSchensted w).1.headD []).countP (· ≤ x)) := by
  have hiff (n : ℕ) : (∃ s, s <+ w ∧ (s ++ [x]).SortedLE ∧ s.length = n) ↔
      n ≤ ((robinsonSchensted w).1.headD []).countP (· ≤ x) := by
    rw [← exists_sortedLE_sublist_length_bounded_iff_le_countP_headD_robinsonSchensted_fst]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    simp [sortedLE_append, sortedLE_nil, and_assoc, and_comm (a := s.length = n)]
  exact ⟨(hiff _).mpr le_rfl, fun n hn => (hiff n).mp hn⟩

/-- If the word `w ++ [x]` has no repeated letters, the number of entries at most `x` in the first
row of the insertion tableau of `w` is the greatest length of a subsequence of `w` that stays
strictly increasing when `x` is appended. By
`TauCeti.headD_robinsonSchensted_append_singleton_fst` it is also the column in which `x` enters
the first row, so this column is one less than the length of a longest increasing subsequence of
`w ++ [x]` ending in `x`. -/
theorem isGreatest_countP_headD_robinsonSchensted_fst_of_nodup {w : List α} {x : α}
    (hw : (w ++ [x]).Nodup) :
    IsGreatest {n | ∃ s, s <+ w ∧ (s ++ [x]).SortedLT ∧ s.length = n}
      (((robinsonSchensted w).1.headD []).countP (· ≤ x)) := by
  have hset : {n | ∃ s, s <+ w ∧ (s ++ [x]).SortedLT ∧ s.length = n} =
      {n | ∃ s, s <+ w ∧ (s ++ [x]).SortedLE ∧ s.length = n} := by
    ext n
    exact exists_congr fun s => and_congr_right fun hs => and_congr_left' <|
      sortedLT_iff_sortedLE_of_sublist hw (hs.append_right [x])
  rw [hset]
  exact isGreatest_countP_headD_robinsonSchensted_fst w x

end TauCeti
