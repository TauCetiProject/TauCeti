/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.KnuthCorrespondence
public import TauCeti.Combinatorics.Words.Plactic
public import TauCeti.Data.List.Standardize
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Standardization commutes with Schensted insertion

The standardization of a word `v` replaces its letters by their ranks, equal letters being ranked
from left to right (`Tuple.standardize`, and `List.stdWord` for lists). The word and its
standardization have the same recording word, and the insertion tableau of the word is that of its
standardization with each label `k` replaced by the `k`-th smallest letter of the word. The same
holds for two-line arrays: standardizing the bottom word and numbering the top word `0, 1, …`
gives the two-line array of a permutation, whose two tableaux become those of the original array on
replacing the label `k` by the `k`-th smallest bottom letter in the insertion tableau, and by the
`k`-th top letter in the recording tableau. This reduces statements about words with repeated
letters, and about matrices of natural numbers, to permutations.

The comparison with insertion follows from the compatibility of insertion with a monotone
relabelling
(`TauCeti.robinsonSchensted_map`, `TauCeti.robinsonSchenstedKnuth_map`), since equal letters of the
word receive increasing ranks from left to right.

Standardization also preserves Knuth equivalence: each Knuth relation exchanges two distinct
adjacent letters, whose ranks are exchanged with them and satisfy the same inequalities.

## Main statements

* `TauCeti.robinsonSchensted_ofFn_eq_map_standardize`: the insertion tableau and the recording word
  of a word, from those of its standardization.
* `TauCeti.robinsonSchensted_stdWord_snd` and `TauCeti.robinsonSchensted_stdWord_fst`: the same,
  for a word given as a list.
* `TauCeti.robinsonSchenstedKnuth_ofFn_eq_map_standardize`: the insertion and recording tableaux of
  a two-line array, from those of the standardization of its bottom word.
* `TauCeti.knuthEquiv_stdWord`: standardization preserves Knuth equivalence.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Lemma 7.11.6, pp. 321--322, and Appendix 1, Definition A1.1.3.
* AxiomMath, *EnumerativeCombinatorics*, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/YoungTableau/RSK/Standardization.lean` (Colin Defant, Apache-2.0),
  whose `rskList_eq_relabel` is the statement for lists of pairs of natural numbers.
-/

public section

namespace TauCeti

open List

variable {α β : Type*} [LinearOrder β] {n : ℕ}

/-- **Standardization commutes with Robinson--Schensted insertion.** The word `v` has the same
recording word as its standardization, and its insertion tableau is that of the standardization
with each label `k` replaced by the `k`-th smallest letter `v (Tuple.sort v k)` of `v`, counting
from `0`. -/
theorem robinsonSchensted_ofFn_eq_map_standardize (v : Fin n → β) :
    robinsonSchensted (ofFn v) =
      ((robinsonSchensted (ofFn (Tuple.standardize v))).1.map (map (v ∘ Tuple.sort v)),
        (robinsonSchensted (ofFn (Tuple.standardize v))).2) := by
  rw [← robinsonSchensted_map (Tuple.monotone_sort v) (Tuple.pairwise_ofFn_standardize v), map_ofFn]
  simp [Tuple.standardize_def, Function.comp_def]

/-- **Standardization commutes with the Robinson--Schensted--Knuth correspondence.** For a two-line
array with top letters `u k` and bottom letters `v k`, let `π` be the standardization of `v`.
The insertion tableau of the array is that of the two-line array `(k, π k)` of the permutation `π`
with each label `k` replaced by the `k`-th smallest bottom letter, and its recording tableau is
that of `(k, π k)` with each label `k` replaced by the `k`-th top letter. The pairs need not be
listed in lexicographic order. -/
theorem robinsonSchenstedKnuth_ofFn_eq_map_standardize (u : Fin n → α) (v : Fin n → β) :
    robinsonSchenstedKnuth (ofFn fun k => (u k, v k)) =
      ((robinsonSchenstedKnuth (ofFn fun k => (k, Tuple.standardize v k))).1.map
          (map (v ∘ Tuple.sort v)),
        (robinsonSchenstedKnuth (ofFn fun k => (k, Tuple.standardize v k))).2.map (map u)) := by
  rw [← robinsonSchenstedKnuth_map u (Tuple.monotone_sort v)
    (by simpa [map_ofFn, Function.comp_def] using Tuple.pairwise_ofFn_standardize v), map_ofFn]
  simp [Tuple.standardize_def, Function.comp_def]

/-- **A word and its standardization have the same recording word.** -/
@[simp]
theorem robinsonSchensted_stdWord_snd (w : List β) :
    (robinsonSchensted w.stdWord).2 = (robinsonSchensted w).2 := by
  conv_rhs => rw [← ofFn_get w, robinsonSchensted_ofFn_eq_map_standardize]
  rw [stdWord_eq_map_val, robinsonSchensted_map_of_strictMono Fin.val_strictMono]

/-- **Destandardization of the insertion tableau**: replacing each label `k` of the insertion
tableau of the standardization of `w` by the `k`-th smallest letter of `w`, counting from `0`, gives
the insertion tableau of `w`. The replacement is stated in `Option β`, as `k` ranges over all
natural numbers. -/
theorem robinsonSchensted_stdWord_fst (w : List β) :
    (robinsonSchensted w.stdWord).1.map (map fun k => (w.mergeSort (· ≤ ·))[k]?) =
      (robinsonSchensted w).1.map (map some) := by
  conv_rhs => rw [← ofFn_get w, robinsonSchensted_ofFn_eq_map_standardize]
  rw [stdWord_eq_map_val, robinsonSchensted_map_of_strictMono Fin.val_strictMono]
  simp [Function.comp_def, getElem_mergeSort]

/-! ### Standardization preserves Knuth equivalence -/

omit [LinearOrder β] in
private theorem getD_append_cons_cons (p q : List β) (a b d : β) (k : ℕ) :
    (p ++ a :: b :: q).getD k d =
      if k < p.length then p.getD k d
      else if k = p.length then a
      else if k = p.length + 1 then b
      else q.getD (k - (p.length + 2)) d := by
  split_ifs with h₀ h₁ h₂
  · exact getD_append _ _ _ _ h₀
  · subst h₁
    rw [getD_append_right _ _ _ _ le_rfl]
    simp
  · subst h₂
    rw [getD_append_right _ _ _ _ (Nat.le_succ _)]
    simp
  · rw [getD_append_right _ _ _ _ (by omega)]
    have hk : k - p.length = (k - (p.length + 2)) + 2 := by omega
    rw [hk]
    simp only [getD_eq_getElem?_getD, getElem?_cons_succ]

private theorem getD_stdWord (w : List β) {k : ℕ} (hk : k < w.length) :
    w.stdWord.getD k 0 = (Tuple.standardize w.get ⟨k, hk⟩ : ℕ) := by
  rw [getD_eq_getElem _ _ (by simpa using hk), getElem_stdWord]

/-- Standardization preserves the weak order of two positions read from left to right. -/
private theorem getD_stdWord_le_iff (w : List β) (d : β) {x y : ℕ} (hxy : x ≤ y)
    (hy : y < w.length) :
    w.stdWord.getD x 0 ≤ w.stdWord.getD y 0 ↔ w.getD x d ≤ w.getD y d := by
  have hx : x < w.length := hxy.trans_lt hy
  rw [getD_stdWord w hx, getD_stdWord w hy, getD_eq_getElem _ _ hx, getD_eq_getElem _ _ hy]
  exact Tuple.standardize_le_standardize_iff
    (show (⟨x, hx⟩ : Fin w.length) ≤ ⟨y, hy⟩ from hxy)

/-- Standardization preserves strict decreases: the later letter is smaller than the earlier one
exactly when its rank is smaller. -/
private theorem getD_stdWord_lt_iff (w : List β) (d : β) {x y : ℕ} (hxy : x < y)
    (hy : y < w.length) :
    w.stdWord.getD y 0 < w.stdWord.getD x 0 ↔ w.getD y d < w.getD x d := by
  have hx : x < w.length := hxy.trans hy
  rw [getD_stdWord w hx, getD_stdWord w hy, getD_eq_getElem _ _ hx, getD_eq_getElem _ _ hy]
  exact Tuple.standardize_lt_standardize_iff_of_lt w.get
    (show (⟨x, hx⟩ : Fin w.length) < ⟨y, hy⟩ from hxy)

omit [LinearOrder β] in
private theorem getD_append_swap {γ : Type*} {n : ℕ} (P Q : List γ) (a b d : γ)
    {i j : Fin n} (hi : (i : ℕ) = P.length) (hj : (j : ℕ) = P.length + 1) (k : Fin n) :
    (P ++ b :: a :: Q).getD k d = (P ++ a :: b :: Q).getD (Equiv.swap i j k) d := by
  by_cases hki : k = i
  · subst hki
    rw [Equiv.swap_apply_left, getD_append_cons_cons, getD_append_cons_cons, hi, hj]
    simp
  by_cases hkj : k = j
  · subst hkj
    rw [Equiv.swap_apply_right, getD_append_cons_cons, getD_append_cons_cons, hi, hj]
    simp
  have h₀ : (k : ℕ) ≠ P.length := fun h => hki (Fin.ext (h.trans hi.symm))
  have h₁ : (k : ℕ) ≠ P.length + 1 := fun h => hkj (Fin.ext (h.trans hj.symm))
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  simp only [getD_append_cons_cons, h₀, h₁, ↓reduceIte]

/-- Swapping two distinct adjacent letters swaps their ranks in the standardization. The ranks
of the prefix and of the suffix stay where they are. -/
private theorem stdWord_append_cons_cons_swap (p q : List β) {a b : β} (hab : a ≠ b) :
    ∃ (P Q : List ℕ) (A B : ℕ), P.length = p.length ∧
      (p ++ a :: b :: q).stdWord = P ++ A :: B :: Q ∧
      (p ++ b :: a :: q).stdWord = P ++ B :: A :: Q := by
  let w := p ++ a :: b :: q
  let w' := p ++ b :: a :: q
  have hlen : w.length = p.length + q.length + 2 := by simp [w]; omega
  have hlen' : w'.length = w.length := by simp [w, w']
  let i : Fin w.length := ⟨p.length, by omega⟩
  let j : Fin w.length := ⟨p.length + 1, by omega⟩
  have hwi : w.get i = a := by
    rw [← getD_eq_get (d := a)]
    simp [w, i]
  have hwj : w.get j = b := by
    rw [← getD_eq_get (d := a)]
    simp [w, j]
  have hw' : w' = ofFn (w.get ∘ Equiv.swap i j) := by
    refine ext_getElem (by simp [hlen']) fun k hk hk' => ?_
    rw [List.getElem_ofFn, Function.comp_apply, ← getD_eq_getElem w' a hk]
    exact (getD_append_swap p q a b a (i := i) (j := j) rfl rfl
      ⟨k, hlen' ▸ hk⟩).trans (getD_eq_get _)
  let s := w.stdWord
  have hs : s.length = w.length := length_stdWord w
  have h₀ : p.length < s.length := by omega
  have h₁ : p.length + 1 < s.length := by omega
  let P := s.take p.length
  let Q := s.drop (p.length + 2)
  let A := s.getD p.length 0
  let B := s.getD (p.length + 1) 0
  have hP : P.length = p.length := by simp [P]; omega
  have hsplit : s = P ++ A :: B :: Q := by
    calc s = s.take p.length ++ s.drop p.length := (take_append_drop _ _).symm
      _ = s.take p.length ++ s.getD p.length 0 :: s.getD (p.length + 1) 0 ::
            s.drop (p.length + 2) := by
        rw [drop_eq_getElem_cons h₀, drop_eq_getElem_cons h₁,
          getD_eq_getElem _ _ h₀, getD_eq_getElem _ _ h₁]
  refine ⟨P, Q, A, B, hP, hsplit, ?_⟩
  change w'.stdWord = P ++ B :: A :: Q
  have hwstd : w'.stdWord =
      ofFn fun t => (Tuple.standardize w.get (Equiv.swap i j t) : ℕ) := by
    rw [hw', stdWord_ofFn]
    congr 1
    funext t
    rw [Tuple.standardize_def, Tuple.sort_comp_swap (i := i) (j := j) rfl
      (by rwa [hwi, hwj]), mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
      ← Tuple.standardize_def]
  have hrlen : (P ++ B :: A :: Q).length = w.length := by
    have := congrArg List.length hsplit
    simp only [length_append, length_cons, hs] at this ⊢
    omega
  rw [hwstd]
  refine ext_getElem (by simp [hrlen]) fun k hk hk' => ?_
  have hk0 : k < w.length := by simpa using hk
  rw [List.getElem_ofFn, ← getD_eq_getElem _ 0 hk',
    getD_append_swap P Q A B 0 (i := i) (j := j) hP.symm (by rw [hP]) ⟨k, hk0⟩]
  rw [← hsplit]
  exact (getD_stdWord w (Equiv.swap i j ⟨k, hk0⟩).isLt).symm

omit [LinearOrder β] in
private theorem getD_append_triple (p q : List β) (a b c d : β) :
    (p ++ a :: b :: c :: q).getD p.length d = a ∧
    (p ++ a :: b :: c :: q).getD (p.length + 1) d = b ∧
    (p ++ a :: b :: c :: q).getD (p.length + 2) d = c := by
  refine ⟨by rw [getD_append_cons_cons]; simp, by rw [getD_append_cons_cons]; simp, ?_⟩
  rw [getD_append_cons_cons]
  simp

/-- **Standardization preserves Knuth equivalence.** If two words `u` and `v` over a linearly
ordered alphabet are Knuth equivalent, then their standardizations are Knuth equivalent. Each
Knuth relation exchanges two distinct adjacent letters, and their ranks satisfy the same
inequalities as the letters themselves. -/
theorem knuthEquiv_stdWord {u v : List β} (h : KnuthEquiv u v) :
    KnuthEquiv u.stdWord v.stdWord := by
  refine h.lift stdWord fun u v hmove => ?_
  cases hmove with
  | @xzy p q x y z hxy hyz =>
    obtain ⟨P, Q, X, Z, hP, h₁, h₂⟩ :=
      stdWord_append_cons_cons_swap p (y :: q) (hxy.trans_lt hyz).ne
    -- The suffix of the exchanged pair begins with the rank of the third letter.
    obtain ⟨Y, Q', rfl⟩ : ∃ Y Q', Q = Y :: Q' := by
      cases Q with
      | nil =>
        have := congrArg List.length h₁
        simp [hP] at this
      | cons Y Q' => exact ⟨Y, Q', rfl⟩
    have hs := getD_append_triple P Q' X Z Y 0
    have hw' := getD_append_triple p q x z y x
    have hXY : X ≤ Y := by
      have key := (getD_stdWord_le_iff (p ++ x :: z :: y :: q) x
        (x := p.length) (y := p.length + 2) (by omega) (by simp)).2
      rw [hw'.1, hw'.2.2] at key
      simpa only [h₁, ← hP, hs.1, hs.2.2] using key hxy
    have hYZ : Y < Z := by
      have key := (getD_stdWord_lt_iff (p ++ x :: z :: y :: q) x
        (x := p.length + 1) (y := p.length + 2) (by omega) (by simp)).2
      rw [hw'.2.1, hw'.2.2] at key
      simpa only [h₁, ← hP, hs.2.1, hs.2.2] using key hyz
    simp only [append_assoc, cons_append, nil_append]
    rw [h₁, h₂]
    simpa only [append_assoc, cons_append, nil_append] using
      (KnuthMove.xzy P Q' hXY hYZ).knuthEquiv
  | @yxz p q x y z hxy hyz =>
    have e₁ : p ++ [y, x, z] ++ q = (p ++ [y]) ++ x :: z :: q := by simp
    have e₂ : p ++ [y, z, x] ++ q = (p ++ [y]) ++ z :: x :: q := by simp
    obtain ⟨P, Q, X, Z, hP, h₁, h₂⟩ :=
      stdWord_append_cons_cons_swap (p ++ [y]) q (hxy.trans_le hyz).ne
    -- The prefix of the exchanged pair ends with the rank of the first letter.
    obtain ⟨P', Y, hP', rfl⟩ : ∃ P' Y, P'.length = p.length ∧ P = P' ++ [Y] := by
      have hlt : p.length < P.length := by simp [hP]
      refine ⟨P.take p.length, P.getD p.length 0, by simp; omega, ?_⟩
      calc P = P.take p.length ++ P.drop p.length := (take_append_drop _ _).symm
        _ = P.take p.length ++ [P.getD p.length 0] := by
          have hempty : P.drop (p.length + 1) = [] := drop_eq_nil_of_le (by simp [hP])
          rw [drop_eq_getElem_cons hlt, getD_eq_getElem _ _ hlt, hempty]
    have h₁' : (p ++ y :: x :: z :: q).stdWord = P' ++ Y :: X :: Z :: Q := by
      simpa [append_assoc] using h₁
    have h₂' : (p ++ y :: z :: x :: q).stdWord = P' ++ Y :: Z :: X :: Q := by
      simpa [append_assoc] using h₂
    have hw := getD_append_triple p q y x z y
    have hs := getD_append_triple P' Q Y X Z 0
    have hXY : X < Y := by
      have key := (getD_stdWord_lt_iff (p ++ y :: x :: z :: q) y
        (x := p.length) (y := p.length + 1) (by omega) (by simp)).2
      rw [hw.1, hw.2.1] at key
      simpa only [h₁', ← hP', hs.1, hs.2.1] using key hxy
    have hYZ : Y ≤ Z := by
      have key := (getD_stdWord_le_iff (p ++ y :: x :: z :: q) y
        (x := p.length) (y := p.length + 2) (by omega) (by simp)).2
      rw [hw.1, hw.2.2] at key
      simpa only [h₁', ← hP', hs.1, hs.2.2] using key hyz
    simp only [append_assoc, cons_append, nil_append]
    rw [h₁', h₂']
    simpa only [append_assoc, cons_append, nil_append] using
      (KnuthMove.yxz P' Q hXY hYZ).knuthEquiv

end TauCeti
