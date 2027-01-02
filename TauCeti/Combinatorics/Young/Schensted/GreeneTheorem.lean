/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.GreeneInvariant
public import TauCeti.Combinatorics.Young.Schensted.WordShape
import Mathlib.Data.List.Flatten
import TauCeti.Combinatorics.Young.Schensted.ColumnInsertion

/-!
# Greene's theorem

Let `λ` be the shape of the insertion tableau of a word `w` over a linear order. **Greene's
theorem** says that the largest size `I_k(w)` of a union of `k` weakly increasing subsequences of
`w` is the number of cells in the first `k` rows of `λ`, and that the largest size `D_k(w)` of a
union of `k` strictly decreasing subsequences is the number of cells in the first `k` columns of
`λ`. So each of the two sequences of Greene invariants determines the shape, and is determined by
it. The case `k = 1` gives the **Erdős–Szekeres theorem**: a word with more than `p * q` letters has
a weakly increasing subsequence with more than `p` letters or a strictly decreasing one with more
than `q`.

Both invariants are the same for all words of a Knuth class (`List.KnuthEquiv.maxUnionLength_le_eq`,
`List.KnuthEquiv.maxUnionLength_gt_eq`), and the class of `w` contains two words read from its
insertion tableau. In the word that reads the rows from the bottom up, each from left to right, a
row is a weakly increasing subsequence, and a strictly decreasing one has at most one letter in each
row. In the word that reads the columns from left to right, each from the bottom up, a column is a
strictly decreasing subsequence, and a weakly increasing one has at most one letter in each column.

## Main statements

* `List.maxUnionLength_le_eq_sum_rowLen`: Greene's theorem for increasing subsequences.
* `List.maxUnionLength_gt_eq_sum_colLen`: Greene's theorem for decreasing subsequences.
* `List.maxUnionLength_le_succ_eq_add_rowLen`, `List.maxUnionLength_gt_succ_eq_add_colLen`: the
  length of row `k` is `I_(k+1) - I_k`, and that of column `k` is `D_(k+1) - D_k`, stated without
  subtraction.
* `List.colLen_zero_wordShape_le_one_iff`, `List.rowLen_zero_wordShape_le_one_iff`: the shape has
  at most one row exactly when the word is weakly increasing, and at most one column exactly when it
  is strictly decreasing.
* `List.wordShape_eq_iff_maxUnionLength_le_eq`, `List.wordShape_eq_iff_maxUnionLength_gt_eq`: two
  words have the same shape if and only if they have the same invariants `I_k`, if and only if they
  have the same invariants `D_k`.
* `List.lt_maxUnionLength_or_lt_maxUnionLength`: the Erdős–Szekeres theorem for words.

## References

* C. Greene, *An extension of Schensted's theorem*, Advances in Math. 14 (1974), 254–265.
* P. Erdős, G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. 2 (1935), 463–470.
* C. Schensted, *Longest increasing and decreasing subsequences*, Canadian Journal of Mathematics 13
  (1961), 179–191.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 3.1.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Theorems 7.23.13, 7.23.17 and A1.1.1.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The main statements generalize, from
  permutations to words that may repeat letters, the following theorems of namespace
  `EnumerativeCombinatorics` in
  `EnumerativeCombinatorics/YoungTableau/Knuth/GreeneInvariants.lean`:
  `sum_rowLen_rskShape_eq_maxIncUnionLength'`, `sum_colLen_rskShape_eq_maxDecUnionLength'`,
  `exists_youngDiagram_maxIncUnionLength_succ` and `rskShape_eq_iff`. The passage to the reading
  word of the insertion tableau follows `maxIncUnionLength_readingWord_rsk_fst` in the same file.
  The bounds by the rows and columns of the tableau follow
  `EnumerativeCombinatorics.maxIncUnionLength_readingWord`,
  `EnumerativeCombinatorics.IsDistinctTableau.card_biUnion_le_sum_length` and
  `EnumerativeCombinatorics.IsDistinctTableau.le_maxIncUnionLength_readingWord` in
  `EnumerativeCombinatorics/YoungTableau/GreeneTheorem.lean`. For columns,
  `EnumerativeCombinatorics.sum_colLen_rskShape_eq_maxDecUnionLength` in
  `EnumerativeCombinatorics/YoungTableau/Schensted.lean` reverses the permutation. Reversal need not
  transpose the shape of a word with repeated letters, so here the column word of the insertion
  tableau is used instead.
-/

public section

namespace List

open TauCeti

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- If `r` holds pairwise on each row, then the first `k` rows are `k` chains of the reading
word. -/
private theorem sum_take_map_length_le_maxUnionLength {γ : Type*} {r : γ → γ → Prop}
    {rows : List (List γ)} (h : ∀ row ∈ rows, row.Pairwise r) (k : ℕ) :
    ((rows.map length).take k).sum ≤ rows.rowsKnuthReadingWord.maxUnionLength r k := by
  have hsub : (rows.take k).rowsKnuthReadingWord <+ rows.rowsKnuthReadingWord := by
    simpa only [rowsKnuthReadingWord_def] using ((take_sublist k rows).reverse).flatten
  refine le_of_eq_of_le ?_ (hsub.maxUnionLength_le r k)
  rw [rowsKnuthReadingWord_def, maxUnionLength_flatten_eq_length
    (fun row hrow => h row (mem_of_mem_take (mem_reverse.mp hrow))) (by simp)]
  simp [← map_take]

/-- If `r` relates no entry of a row to a later one, then `k` chains of the reading word cover at
most `k` entries of each row. -/
private theorem maxUnionLength_rowsKnuthReadingWord_le {γ : Type*} {r : γ → γ → Prop}
    {rows : List (List γ)} (h : ∀ row ∈ rows, row.Pairwise fun a b => ¬ r a b) (k : ℕ) :
    rows.rowsKnuthReadingWord.maxUnionLength r k ≤ ((rows.map length).map (min k)).sum := by
  rw [rowsKnuthReadingWord_def]
  refine (maxUnionLength_flatten_le r rows.reverse k).trans_eq ?_
  rw [map_congr_left fun row hrow => (h row (mem_reverse.mp hrow)).maxUnionLength_eq_min k]
  simp [Function.comp_def]

/-- **Greene's theorem**: the largest size of a union of `k` weakly increasing subsequences of a
word is the number of cells in the first `k` rows of its insertion tableau. -/
theorem maxUnionLength_le_eq_sum_rowLen (w : List α) (k : ℕ) :
    w.maxUnionLength (· ≤ ·) k = ∑ i ∈ Finset.range k, w.wordShape.rowLen i := by
  have h := isTableauRows_robinsonSchensted_fst w
  apply le_antisymm
  · have hw := knuthEquiv_reverse_rowsKnuthReadingWord_transpose_robinsonSchensted w
    rw [hw.maxUnionLength_le_eq, maxUnionLength_reverse]
    refine (maxUnionLength_rowsKnuthReadingWord_le (fun col hcol =>
      (h.transpose.sortedLT col hcol).pairwise.imp not_le_of_gt) k).trans_eq ?_
    rw [← rowLens_transpose_wordShape, YoungDiagram.sum_map_min_rowLens]
    simp only [YoungDiagram.colLen_transpose]
  · rw [(knuthEquiv_rowsKnuthReadingWord_robinsonSchensted w).maxUnionLength_le_eq,
      ← YoungDiagram.sum_take_rowLens, rowLens_wordShape]
    exact sum_take_map_length_le_maxUnionLength (fun row hrow => (h.sortedLE row hrow).pairwise) k

/-- **Greene's theorem for decreasing subsequences**: the largest size of a union of `k` strictly
decreasing subsequences of a word is the number of cells in the first `k` columns of its insertion
tableau. -/
theorem maxUnionLength_gt_eq_sum_colLen (w : List α) (k : ℕ) :
    w.maxUnionLength (· > ·) k = ∑ j ∈ Finset.range k, w.wordShape.colLen j := by
  have h := isTableauRows_robinsonSchensted_fst w
  apply le_antisymm
  · rw [(knuthEquiv_rowsKnuthReadingWord_robinsonSchensted w).maxUnionLength_gt_eq,
      ← YoungDiagram.sum_map_min_rowLens, rowLens_wordShape]
    exact maxUnionLength_rowsKnuthReadingWord_le
      (fun row hrow => (h.sortedLE row hrow).pairwise.imp not_lt_of_ge) k
  · have hw := knuthEquiv_reverse_rowsKnuthReadingWord_transpose_robinsonSchensted w
    rw [hw.maxUnionLength_gt_eq, maxUnionLength_reverse]
    simp only [← YoungDiagram.rowLen_transpose]
    rw [← YoungDiagram.sum_take_rowLens, rowLens_transpose_wordShape]
    exact sum_take_map_length_le_maxUnionLength
      (fun col hcol => (h.transpose.sortedLT col hcol).pairwise) k

/-- Allowing one more weakly increasing subsequence, after `k` of them, covers as many further
letters as row `k` of the shape has cells. -/
theorem maxUnionLength_le_succ_eq_add_rowLen (w : List α) (k : ℕ) :
    w.maxUnionLength (· ≤ ·) (k + 1) =
      w.maxUnionLength (· ≤ ·) k + w.wordShape.rowLen k := by
  simp only [maxUnionLength_le_eq_sum_rowLen, Finset.sum_range_succ]

/-- Allowing one more strictly decreasing subsequence, after `k` of them, covers as many further
letters as column `k` of the shape has cells. -/
theorem maxUnionLength_gt_succ_eq_add_colLen (w : List α) (k : ℕ) :
    w.maxUnionLength (· > ·) (k + 1) =
      w.maxUnionLength (· > ·) k + w.wordShape.colLen k := by
  simp only [maxUnionLength_gt_eq_sum_colLen, Finset.sum_range_succ]

/-- **The shape of a word has at most one column exactly when the word is strictly decreasing.** -/
theorem rowLen_zero_wordShape_le_one_iff {w : List α} :
    w.wordShape.rowLen 0 ≤ 1 ↔ w.SortedGT := by
  rw [← Finset.sum_range_one w.wordShape.rowLen, ← maxUnionLength_le_eq_sum_rowLen,
    maxUnionLength_one_le_one_iff, sortedGT_iff_pairwise]
  simp only [not_le, gt_iff_lt]

/-- **The shape of a word has at most one row exactly when the word is weakly increasing.** -/
theorem colLen_zero_wordShape_le_one_iff {w : List α} :
    w.wordShape.colLen 0 ≤ 1 ↔ w.SortedLE := by
  rw [← Finset.sum_range_one w.wordShape.colLen, ← maxUnionLength_gt_eq_sum_colLen,
    maxUnionLength_one_le_one_iff, sortedLE_iff_pairwise]
  simp only [gt_iff_lt, not_lt]

/-- Two words, over possibly different linear orders, have insertion tableaux of the same shape if
and only if they have the same invariants `I_k`. -/
theorem wordShape_eq_iff_maxUnionLength_le_eq {u : List α} {v : List β} :
    u.wordShape = v.wordShape ↔
      ∀ k, u.maxUnionLength (· ≤ ·) k = v.maxUnionLength (· ≤ ·) k := by
  simp only [maxUnionLength_le_eq_sum_rowLen, YoungDiagram.eq_iff_forall_sum_range_rowLen_eq]

/-- Two words, over possibly different linear orders, have insertion tableaux of the same shape if
and only if they have the same invariants `D_k`. -/
theorem wordShape_eq_iff_maxUnionLength_gt_eq {u : List α} {v : List β} :
    u.wordShape = v.wordShape ↔
      ∀ k, u.maxUnionLength (· > ·) k = v.maxUnionLength (· > ·) k := by
  simp only [maxUnionLength_gt_eq_sum_colLen, YoungDiagram.eq_iff_forall_sum_range_colLen_eq]

/-- **The Erdős–Szekeres theorem** for words: a word with more than `p * q` letters has a weakly
increasing subsequence with more than `p` letters or a strictly decreasing one with more than `q`
letters. By `List.le_maxUnionLength_one_iff` these are lower bounds for the invariants `I_1` and
`D_1`. -/
theorem lt_maxUnionLength_or_lt_maxUnionLength {w : List α} {p q : ℕ} (h : p * q < w.length) :
    p < w.maxUnionLength (· ≤ ·) 1 ∨ q < w.maxUnionLength (· > ·) 1 := by
  rw [maxUnionLength_le_eq_sum_rowLen, maxUnionLength_gt_eq_sum_colLen,
    Finset.sum_range_one, Finset.sum_range_one]
  by_contra! hpq
  refine h.not_ge ?_
  rw [← card_wordShape, mul_comm]
  exact (YoungDiagram.card_le_colLen_zero_mul_rowLen_zero _).trans (Nat.mul_le_mul hpq.2 hpq.1)

end List
