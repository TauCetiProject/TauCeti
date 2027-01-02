/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.KnuthCorrespondence
public import TauCeti.Combinatorics.Young.Schensted.WordShape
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

All of it follows from the compatibility of insertion with a monotone relabelling
(`TauCeti.robinsonSchensted_map`, `TauCeti.robinsonSchenstedKnuth_map`), since equal letters of the
word receive increasing ranks from left to right.

## Main statements

* `TauCeti.robinsonSchensted_ofFn_eq_map_standardize`: the insertion tableau and the recording word
  of a word, from those of its standardization.
* `TauCeti.robinsonSchensted_stdWord_snd` and `TauCeti.robinsonSchensted_stdWord_fst`: the same,
  for a word given as a list.
* `List.Perm.knuthEquiv_stdWord_iff`: two words with the same letters are Knuth equivalent exactly
  when their standardizations are.
* `List.wordShape_ofFn_standardize` and `List.wordShape_stdWord`: a word and its standardization
  have the same shape.
* `TauCeti.robinsonSchenstedKnuth_ofFn_eq_map_standardize`: the insertion and recording tableaux of
  a two-line array, from those of the standardization of its bottom word.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Lemma 7.11.6, pp. 321--322.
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

/-- **Words with the same letters are Knuth equivalent exactly when their standardizations are.**
The letters matter: the words `0 0` and `0 1` have the same standardization. -/
theorem _root_.List.Perm.knuthEquiv_stdWord_iff {u v : List β} (h : u.Perm v) :
    KnuthEquiv u.stdWord v.stdWord ↔ KnuthEquiv u v := by
  refine ⟨fun hk => ?_, fun hk => hk.stdWord⟩
  have hsort : u.mergeSort (· ≤ ·) = v.mergeSort (· ≤ ·) :=
    ((mergeSort_perm u _).trans (h.trans (mergeSort_perm v _).symm)).eq_of_sortedLE
      sortedLE_mergeSort sortedLE_mergeSort
  rw [knuthEquiv_iff_robinsonSchensted_fst_eq] at hk ⊢
  refine map_injective_iff.mpr (map_injective_iff.mpr (Option.some_injective β)) ?_
  rw [← robinsonSchensted_stdWord_fst, ← robinsonSchensted_stdWord_fst, hk, hsort]

/-- **A word and its standardization have the same shape.** -/
@[simp]
theorem _root_.List.wordShape_ofFn_standardize (v : Fin n → β) :
    (ofFn (Tuple.standardize v)).wordShape = (ofFn v).wordShape := by
  rw [← wordShape_map (Tuple.monotone_sort v) (Tuple.pairwise_ofFn_standardize v), map_ofFn]
  simp [Tuple.standardize_def, Function.comp_def]

/-- A word given as a list and its standardization have the same shape. -/
@[simp↓]
theorem _root_.List.wordShape_stdWord (w : List β) : w.stdWord.wordShape = w.wordShape := by
  rw [stdWord_eq_map_val, wordShape_map_of_strictMono Fin.val_strictMono,
    wordShape_ofFn_standardize, ofFn_get]

end TauCeti
