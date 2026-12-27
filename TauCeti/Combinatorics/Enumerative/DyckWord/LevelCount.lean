/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord.AreaSequence
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Enumerative.StarsAndBars

/-!
# Dyck paths with prescribed numbers of rows of each area

The area sequence of a Dyck path starts with `0` and rises by at most `1` at each step. This file
counts the Dyck paths whose area sequence is an arrangement of a given multiset `M`: if `M` has
`aᵢ` elements equal to `i`, there are `∏ᵢ ((aᵢ, aᵢ₊₁))` of them, where `((a, b))` is the multiset
coefficient `Nat.multichoose a b`.

## Main results

* `TauCeti.DyckArea.card_filter_map_eq`: the number of Dyck paths with a given multiset of areas of
  the rows.

## Implementation notes

The areas are placed level by level. In a word that starts with `0` and rises by at most `1` at
each step, and whose letters are at most `p + 1`, the letters `p + 1` form runs that directly
follow letters `p`, so the word is given by the word of its other letters together with one run
length, possibly `0`, for each letter `p`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.4, Theorem 2.4.4.
* C. Defant, AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/InclusionExclusion/ShiftedSequenceCount.lean`: the definition
  `insertRuns` and the count of words level by level are adapted from
  `EnumerativeCombinatorics.insertRuns`,
  `EnumerativeCombinatorics.setOf_isChain_coe_eq_image_insertRuns` and
  `EnumerativeCombinatorics.ncard_isChain_coe_eq`, where the letters are integers and the falls,
  not the rises, are at most `1`.
-/

public section

open List

namespace TauCeti

namespace DyckArea

/-! ### Inserting runs of the largest letter -/

/-- Insert into the word `w`, right after the `i`-th letter `p`, a run of `r[i]` letters `p + 1`.
Missing entries of `r` count as `0`. -/
private def insertRuns (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: w, r =>
    if x = p then x :: (replicate (r.headD 0) (p + 1) ++ insertRuns p w r.tail)
    else x :: insertRuns p w r

variable {p : ℕ} {w r L : List ℕ} {M : Multiset ℕ}

private theorem head?_insertRuns (p : ℕ) (w r : List ℕ) : (insertRuns p w r).head? = w.head? := by
  cases w with
  | nil => rfl
  | cons x w => rw [insertRuns]; split_ifs <;> rfl

/-- The letters of `insertRuns p w r` are those of `w` and `r.sum` letters `p + 1`. -/
private theorem coe_insertRuns (hr : r.length = w.count p) :
    (insertRuns p w r : Multiset ℕ) = w + Multiset.replicate r.sum (p + 1) := by
  induction w generalizing r with
  | nil => simp_all [insertRuns]
  | cons x w ih =>
    by_cases hx : x = p
    · cases r with
      | nil => simp [hx] at hr
      | cons a r =>
        have := ih (r := r) (by simpa [hx] using hr)
        simp only [insertRuns, hx, ↓reduceIte, headD_cons, tail_cons, sum_cons,
          Multiset.replicate_add, ← Multiset.cons_coe, ← Multiset.coe_add, this,
          Multiset.coe_replicate, Multiset.cons_add]
        rw [add_left_comm]
    · have := ih (r := r) (by simpa [count_cons_of_ne hx] using hr)
      simp only [insertRuns, hx, ↓reduceIte, ← Multiset.cons_coe, this, Multiset.cons_add]

/-- Inserting the runs keeps every rise of the word at most `1`. -/
private theorem isChain_insertRuns (h : w.IsChain fun x y ↦ y ≤ x + 1) (r : List ℕ) :
    (insertRuns p w r).IsChain fun x y ↦ y ≤ x + 1 := by
  induction w generalizing r with
  | nil => simp [insertRuns]
  | cons x w ih =>
    rw [isChain_cons] at h
    rw [insertRuns]
    split_ifs with hx
    · rw [← cons_append, isChain_append, head?_insertRuns]
      refine ⟨?_, ih h.2 _, fun a ha y hy ↦ (h.1 y hy).trans ?_⟩
      · rw [isChain_cons]
        exact ⟨by grind, isChain_replicate_of_rel _ (Nat.le_succ _)⟩
      · grind
    · rw [isChain_cons, head?_insertRuns]
      exact ⟨h.1, ih h.2 r⟩

/-- Deleting the inserted letters gives the word back. -/
private theorem filter_insertRuns (hw : p + 1 ∉ w) (r : List ℕ) :
    (insertRuns p w r).filter (· ≠ p + 1) = w := by
  induction w generalizing r with
  | nil => rfl
  | cons x w ih =>
    rw [mem_cons, not_or] at hw
    rw [insertRuns]
    split_ifs <;> simpa [Ne.symm hw.1] using ih hw.2 _

/-- The lengths of the runs can be read off. -/
private theorem insertRuns_right_injective {r' : List ℕ} (hw : p + 1 ∉ w)
    (hr : r.length = w.count p) (hr' : r'.length = w.count p)
    (h : insertRuns p w r = insertRuns p w r') : r = r' := by
  induction w generalizing r r' with
  | nil => simp_all
  | cons x w ih =>
    rw [mem_cons, not_or] at hw
    by_cases hx : x = p
    · obtain ⟨a, r, rfl⟩ := exists_cons_of_length_eq_add_one (by simpa [hx] using hr)
      obtain ⟨a', r', rfl⟩ := exists_cons_of_length_eq_add_one (by simpa [hx] using hr')
      have hstop (r : List ℕ) : (insertRuns p w r).takeWhile (· = p + 1) = [] := by
        rw [← head?_eq_none_iff, head?_takeWhile, head?_insertRuns, Option.filter_eq_none_iff]
        grind [mem_of_mem_head?]
      simp only [insertRuns, hx, ↓reduceIte, headD_cons, tail_cons, cons.injEq, true_and] at h
      obtain rfl : a = a' := by
        have := congrArg (length ∘ takeWhile (· = p + 1)) h
        simpa [takeWhile_append_of_pos, hstop] using this
      rw [ih hw.2 (by simpa [hx] using hr) (by simpa [hx] using hr') (append_cancel_left h)]
    · simp only [insertRuns, hx, ↓reduceIte, cons.injEq, true_and] at h
      exact ih hw.2 (by simpa [count_cons_of_ne hx] using hr)
        (by simpa [count_cons_of_ne hx] using hr') h

/-- A word with letters at most `p + 1` and rises at most `1` is an initial run of letters `p + 1`
followed by a word of the form `insertRuns p w r`. -/
private theorem exists_eq_replicate_append_insertRuns (hL : ∀ x ∈ L, x ≤ p + 1)
    (h : L.IsChain fun x y ↦ y ≤ x + 1) :
    ∃ k w r, L = replicate k (p + 1) ++ insertRuns p w r ∧ p + 1 ∉ w ∧
      (w.IsChain fun x y ↦ y ≤ x + 1) ∧ r.length = w.count p := by
  induction L with
  | nil => exact ⟨0, [], [], by simp [insertRuns]⟩
  | cons x L ih =>
    rw [isChain_cons] at h
    rw [forall_mem_cons] at hL
    obtain ⟨k, w, r, rfl, hw, hc, hr⟩ := ih hL.2 h.2
    obtain rfl | hxp := eq_or_ne x (p + 1)
    · exact ⟨k + 1, w, r, by rw [replicate_succ, cons_append], hw, hc, hr⟩
    have hx : x ≤ p := by omega
    -- Every letter of `w` can follow `x`: for `x = p` because it is at most `p + 1`, and for
    -- `x < p` because there is no initial run.
    have hk : x = p ∨ k = 0 := by
      cases k with
      | zero => exact .inr rfl
      | succ k => exact .inl (hx.antisymm (by simpa [replicate_succ] using h.1))
    have hhead : ∀ y ∈ w.head?, y ≤ x + 1 := by
      intro y hy
      rw [← head?_insertRuns p w r] at hy
      obtain rfl | rfl := hk
      · exact hL.2 y (mem_append_right _ (mem_of_mem_head? hy))
      · exact h.1 y (by simpa using hy)
    have hc' := isChain_cons.2 ⟨hhead, hc⟩
    have hw' : p + 1 ∉ x :: w := by simp [Ne.symm hxp, hw]
    obtain rfl | hxp' := eq_or_ne x p
    · exact ⟨0, x :: w, k :: r, by simp [insertRuns], hw', hc', by simp [hr]⟩
    · exact ⟨0, x :: w, r, by simp [insertRuns, hxp', hk.resolve_left hxp'], hw', hc',
        by rw [count_cons_of_ne hxp', hr]⟩

/-! ### Counting words -/

/-- The words with letters `M` that start with `0` and whose rises are at most `1`. -/
private def levelWords (M : Multiset ℕ) : Set (List ℕ) :=
  {w | (∀ x ∈ w.head?, x = 0) ∧ (w.IsChain fun x y ↦ y ≤ x + 1) ∧ (w : Multiset ℕ) = M}

/-- The words with letters `M`, all at most `p + 1`, are obtained from the words with the letters of
`M` other than `p + 1` by inserting one run of letters `p + 1` after each letter `p`. -/
private theorem levelWords_eq_image (hM : ∀ x ∈ M, x ≤ p + 1) :
    levelWords M = (fun x : List ℕ × List ℕ ↦ insertRuns p x.1 x.2) ''
      (levelWords (M.filter (· ≠ p + 1)) ×ˢ
        {r | r.length = M.count p ∧ r.sum = M.count (p + 1)}) := by
  ext L
  simp only [levelWords, Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨h0, hc, rfl⟩
    obtain ⟨k, w, r, rfl, hw, hcw, hr⟩ :=
      exists_eq_replicate_append_insertRuns (by simpa using hM) hc
    obtain rfl : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => simp [replicate_succ] at h0
    rw [replicate_zero, nil_append] at h0 ⊢
    have hcoe := coe_insertRuns hr
    refine ⟨w, r, ⟨⟨by rwa [head?_insertRuns] at h0, hcw, ?_⟩, ?_, ?_⟩, rfl⟩
    · rw [Multiset.filter_coe, filter_insertRuns hw]
    · simp [hcoe, hr, Multiset.count_replicate]
    · simp [hcoe, count_eq_zero.2 hw]
  · rintro ⟨w, r, ⟨⟨h0, hc, hw⟩, hr, hs⟩, rfl⟩
    have hr' : r.length = w.count p := by
      rw [hr, ← Multiset.coe_count, hw, Multiset.count_filter_of_pos (by omega)]
    refine ⟨by rwa [head?_insertRuns], isChain_insertRuns hc r, ?_⟩
    rw [coe_insertRuns hr', hw, hs, ← Multiset.filter_eq', add_comm]
    exact Multiset.filter_add_not (· = p + 1) M

private theorem ncard_levelWords {D : ℕ} (hM : ∀ x ∈ M, x ≤ D) :
    (levelWords M).ncard = ∏ i ∈ Finset.range D, (M.count i).multichoose (M.count (i + 1)) := by
  induction D generalizing M with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ n, M = Multiset.replicate n 0 :=
      ⟨_, Multiset.eq_replicate_card.2 fun x hx ↦ Nat.le_zero.1 (hM x hx)⟩
    rw [Finset.range_zero, Finset.prod_empty, Set.ncard_eq_one]
    refine ⟨replicate n 0, Set.eq_singleton_iff_unique_mem.2 ⟨⟨?_, ?_, ?_⟩, fun w hw ↦ ?_⟩⟩
    · grind
    · exact isChain_replicate_of_rel _ (Nat.zero_le _)
    · rw [Multiset.coe_replicate]
    · rw [← perm_replicate, ← Multiset.coe_eq_coe, hw.2.2, Multiset.coe_replicate]
  | succ p ih =>
    have hcount {i : ℕ} (hi : i ≤ p) : (M.filter (· ≠ p + 1)).count i = M.count i :=
      Multiset.count_filter_of_pos (by omega)
    rw [levelWords_eq_image hM, Set.InjOn.ncard_image, Set.ncard_prod, ih, Finset.prod_range_succ]
    · congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [hcount (Finset.mem_range.1 hi).le, hcount (Finset.mem_range.1 hi)]
      · rw [← Nat.card_coe_set_eq]
        exact (card_length_sum_eq_choose _ _).trans (Nat.multichoose_eq _ _).symm
    · intro x hx
      have := hM x (Multiset.mem_of_mem_filter hx)
      have := Multiset.of_mem_filter hx
      omega
    · have hnot {w : List ℕ} (hw : w ∈ levelWords (M.filter (· ≠ p + 1))) : p + 1 ∉ w := by
        rw [← Multiset.mem_coe, hw.2.2]
        simp
      have hlen {w r : List ℕ} (hw : w ∈ levelWords (M.filter (· ≠ p + 1)))
          (hr : r.length = M.count p) : r.length = w.count p := by
        rw [hr, ← Multiset.coe_count, hw.2.2, hcount le_rfl]
      rintro ⟨w, r⟩ ⟨hw, hr⟩ ⟨w', r'⟩ ⟨hw', hr'⟩ h
      dsimp only at hw hr hw' hr' h
      obtain rfl : w = w' := by
        rw [← filter_insertRuns (hnot hw) r, h, filter_insertRuns (hnot hw') r']
      rw [insertRuns_right_injective (hnot hw) (hlen hw hr.1) (hlen hw hr'.1) h]

/-! ### Counting area sequences -/

/-- **The number of Dyck paths with prescribed areas of the rows.** Let `M` be a multiset of `n`
natural numbers, all at most `D`. The Dyck paths of size `n` whose rows have the areas `M` number
`∏_{i < D} ((aᵢ, aᵢ₊₁))`, where `aᵢ` is the multiplicity of `i` in `M` and
`((a, b)) = Nat.multichoose a b`. -/
theorem card_filter_map_eq {n D : ℕ} {M : Multiset ℕ} (hn : M.card = n) (hM : ∀ x ∈ M, x ≤ D) :
    (Finset.univ.filter fun a : DyckArea n ↦ Finset.univ.val.map a = M).card =
      ∏ i ∈ Finset.range D, (M.count i).multichoose (M.count (i + 1)) := by
  rw [← ncard_levelWords hM, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ (List.ofFn_injective.comp DFunLike.coe_injective)]
  congr 1
  ext w
  simp only [levelWords, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
    Set.mem_ofPred_eq, Function.comp_apply, Fin.univ_val_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(exists_ofFn_eq_iff.1 ⟨a, rfl⟩).2.1, (exists_ofFn_eq_iff.1 ⟨a, rfl⟩).2.2, ha⟩
  · rintro ⟨h0, hc, rfl⟩
    obtain ⟨a, rfl⟩ := exists_ofFn_eq_iff.2 ⟨hn, h0, hc⟩
    exact ⟨a, rfl, rfl⟩

end DyckArea

end TauCeti
