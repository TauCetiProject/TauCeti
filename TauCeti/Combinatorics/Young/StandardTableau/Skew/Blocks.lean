/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Skew.KnuthReadingWord
import TauCeti.Data.Finsupp.BlockIndex

/-!
# Blocks of labels of a standardization

Let `L` be a semistandard skew tableau with content `c`, and let `N_k = c 0 + ⋯ + c (k - 1)` be the
number of its entries less than `k`. Standardization gives the cells with the letter `k` the labels
in the block `[N_k, N_(k+1))`, and more generally the cells with letters in `[k, l)` the labels in
`[N_k, N_l)`. In the Knuth reading words of `L` and of its standardization, these letters and these
labels form words with the same standardization
(`TauCeti.SkewSemistandardYoungTableau.stdWord_filter_knuthReadingWord_standardize`). So statements
about the letters of `L` in an interval are statements about an interval of labels of its
standardization.

The blocks also decide which standard tableaux are standardizations. A standard skew tableau with as
many cells as `c` has letters is the standardization of a tableau with content `c` exactly when, for
every `k`, its Knuth reading word contains the labels of the block `[N_k, N_(k+1))` in increasing
order (`TauCeti.SkewStandardYoungTableau.exists_content_eq_standardize_eq_iff`). Equivalently, the
labels of each block form Knuth equivalent words in `T` and in the standardization of any given
tableau with content `c`
(`TauCeti.SkewStandardYoungTableau.exists_content_eq_standardize_eq_iff_knuthEquiv`).

For example, let `c = (2, 1)`, with the blocks `{0, 1}` and `{2}`. The standard tableau with rows
`0 1` and `2` has the Knuth reading word `2 0 1` and is the standardization of the tableau with rows
`0 0` and `1`. The one with rows `0 2` and `1` has the Knuth reading word `1 0 2`, in which `1`
comes before `0`, and it is not the standardization of a tableau with two entries `0` and one entry
`1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), the proof of Lemma A1.3.6, pp. 433--434.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The recognition of standardizations follows
  `EnumerativeCombinatorics.exists_content_standardization_of_pairwise` and
  `EnumerativeCombinatorics.exists_content_standardization_iff_jdtEquiv_restrictEntries`, with its
  tableau `EnumerativeCombinatorics.blockIndexTableau`, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/StandardizationJdt.lean`. There the
  content is a partition. That the labels of a block of a standardization are read in increasing
  order is there part of
  `EnumerativeCombinatorics.restrictEntries_standardization_cells_and_readingWord`, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/Standardization.lean`; here it is
  deduced from a statement about words, `List.stdWord_filter_stdWord`.
-/

public section

namespace TauCeti

open List

variable {inner outer : YoungDiagram}

namespace SkewSemistandardYoungTableau

/-- **Blocks of the Knuth reading word of a standardization**: the letters in `[k, l)` of the Knuth
reading word of `T`, and the letters of the Knuth reading word of the standardization of `T` from
the number of entries less than `k` up to the number of entries less than `l`, form words with the
same standardization. -/
theorem stdWord_filter_knuthReadingWord_standardize (T : SkewSemistandardYoungTableau inner outer)
    (k l : ℕ) :
    (T.standardize.toSemistandard.knuthReadingWord.filter (· ∈ Set.Ico
      (∑ i ∈ Finset.range k, T.content i) (∑ i ∈ Finset.range l, T.content i))).stdWord =
      (T.knuthReadingWord.filter (· ∈ Set.Ico k l)).stdWord := by
  have hsum (n : ℕ) :
      ∑ i ∈ Finset.range n, T.content i = T.knuthReadingWord.countP (· < n) := by
    simp only [← count_knuthReadingWord, ← Finset.sum_filter_count_eq_countP]
    exact (Finset.sum_subset (fun i => by simp) fun i hi h => count_eq_zero.mpr fun hw =>
      h (Finset.mem_filter.mpr ⟨mem_toFinset.mpr hw, Finset.mem_range.mp hi⟩)).symm
  rw [T.knuthReadingWord_toSemistandard_standardize, hsum, hsum, stdWord_filter_stdWord]

end SkewSemistandardYoungTableau

namespace SkewStandardYoungTableau

open SkewSemistandardYoungTableau

/-- **Recognition of the standardizations of the tableaux with a given content**: let `c` have as
many letters as the skew shape has cells. A standard tableau `T` is the standardization of a tableau
with content `c` exactly when, for every `k`, the `c k` labels starting from `c 0 + ⋯ + c (k - 1)`
occur in increasing order in the Knuth reading word of `T`. -/
theorem exists_content_eq_standardize_eq_iff (T : SkewStandardYoungTableau inner outer)
    {c : ℕ →₀ ℕ} (hc : c.degree = outer.card - inner.card) :
    (∃ L : SkewSemistandardYoungTableau inner outer, L.content = c ∧ L.standardize = T) ↔
      ∀ k, (T.toSemistandard.knuthReadingWord.filter (· ∈ Set.Ico
        (∑ i ∈ Finset.range k, c i) (∑ i ∈ Finset.range (k + 1), c i))).SortedLE := by
  constructor
  · rintro ⟨L, rfl, rfl⟩ k
    rw [← sortedLE_stdWord_iff, L.stdWord_filter_knuthReadingWord_standardize,
      sortedLE_stdWord_iff, sortedLE_iff_pairwise]
    -- The letters of a block of the standardization of `L` come from the letters `k` of `L`.
    refine pairwise_of_forall_mem_list fun a ha b hb => ?_
    simp only [mem_filter, Set.mem_Ico, decide_eq_true_eq] at ha hb
    omega
  intro h
  have hlt (a : ↥(outer.cells \ inner.cells)) : (T a : ℕ) < c.degree := (T a).isLt.trans_eq hc.symm
  have hT (a b : ↥(outer.cells \ inner.cells)) (hab : T a < T b)
      (he : c.blockIndex (T a) = c.blockIndex (T b)) : a.val.2 < b.val.2 := by
    by_contra! hle
    rcases le_or_gt b.val.1 a.val.1 with h₁ | h₁
    · have hba : b ≤ a := Subtype.coe_le_coe.mp (Prod.le_def.mpr ⟨h₁, hle⟩)
      exact (T.strictMono.monotone hba).not_gt hab
    -- Otherwise `b` is read before `a`, and the labels of their common block increase.
    have hba := rel_of_pairwise_knuthReadingWord
      (pairwise_filter.mp (h (c.blockIndex (T b))).pairwise) b.property a.property h₁
    simp only [toSemistandard_apply, decide_eq_true_eq] at hba
    exact (hba ((Finsupp.blockIndex_eq_iff (hlt b)).mp rfl)
      ((Finsupp.blockIndex_eq_iff (hlt a)).mp he)).not_gt hab
  refine ⟨T.destandardize c.blockIndex c.monotone_blockIndex hT, ?_, standardize_destandardize⟩
  ext k
  rw [← count_knuthReadingWord, knuthReadingWord_destandardize,
    (T.knuthReadingWord_toSemistandard_perm_range.map _).count_eq, ← hc,
    ← c.card_filter_blockIndex_eq k]
  simp [count_eq_countP, countP_eq_length_filter, filter_map, Function.comp_def,
    _root_.beq_eq_decide, Finset.card_def, ← Multiset.coe_range]

/-- **Recognition of standardizations by comparison**: let `T` be a standard tableau with at most as
many cells as the semistandard tableau `S`. Then `T` is the standardization of a tableau with the
content of `S` exactly when, for every `k`, the labels that the standardization of `S` gives to the
entries `k` of `S` form Knuth equivalent words in the Knuth reading words of `T` and of the
standardization of `S`. -/
theorem exists_content_eq_standardize_eq_iff_knuthEquiv {inner' outer' : YoungDiagram}
    (T : SkewStandardYoungTableau inner outer) {S : SkewSemistandardYoungTableau inner' outer'}
    (hcard : outer.card - inner.card ≤ outer'.card - inner'.card) :
    (∃ L : SkewSemistandardYoungTableau inner outer, L.content = S.content ∧ L.standardize = T) ↔
      ∀ k, KnuthEquiv
        (T.toSemistandard.knuthReadingWord.filter (· ∈ Set.Ico
          (∑ i ∈ Finset.range k, S.content i) (∑ i ∈ Finset.range (k + 1), S.content i)))
        (S.standardize.toSemistandard.knuthReadingWord.filter (· ∈ Set.Ico
          (∑ i ∈ Finset.range k, S.content i) (∑ i ∈ Finset.range (k + 1), S.content i))) := by
  have hS := (S.standardize.exists_content_eq_standardize_eq_iff S.sum_content).mp ⟨S, rfl, rfl⟩
  obtain hlt | hcard := hcard.lt_or_eq
  · -- The label `|outer| - |inner|` occurs in the standardization of `S`, but not in `T`.
    refine iff_of_false (fun ⟨L, hL, _⟩ => hlt.ne ?_) fun h => ?_
    · rw [← S.sum_content, ← L.sum_content, hL]
    have hm := Set.mem_Ico.mp <|
      (Finsupp.blockIndex_eq_iff (hlt.trans_eq S.sum_content.symm)).mp rfl
    have := (h (S.content.blockIndex (outer.card - inner.card))).perm.mem_iff
      (a := outer.card - inner.card)
    simp only [mem_filter, T.knuthReadingWord_toSemistandard_perm_range.mem_iff,
      S.standardize.knuthReadingWord_toSemistandard_perm_range.mem_iff, mem_range, Set.mem_Ico,
      decide_eq_true_eq] at this
    omega
  have hperm : T.toSemistandard.knuthReadingWord.Perm
      S.standardize.toSemistandard.knuthReadingWord :=
    knuthReadingWord_perm_iff.mpr (by ext; simp [hcard])
  rw [T.exists_content_eq_standardize_eq_iff (S.sum_content.trans hcard.symm)]
  refine forall_congr' fun k => ⟨fun hT => ?_, fun h => h.eq_of_sortedLE (hS k) ▸ hS k⟩
  rw [(hperm.filter _).eq_of_sortedLE hT (hS k)]

end SkewStandardYoungTableau

end TauCeti
