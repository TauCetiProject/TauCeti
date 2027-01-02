/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Rectification
import TauCeti.Combinatorics.Young.Schensted.Standardize

/-!
# Blocks of labels of a standardization

Let `L` be a semistandard skew tableau with content `c`, and let `N_k = c 0 + ⋯ + c (k - 1)` be the
number of its entries less than `k`. Standardization gives the cells with the letter `k` the labels
in the block `[N_k, N_(k+1))`, and more generally the cells with letters in `[k, l)` the labels in
`[N_k, N_l)`. So statements about the letters of `L` in an interval are statements about an interval
of labels of its standardization:

* the two intervals of the Knuth reading words have the same standardization
  (`TauCeti.SkewSemistandardYoungTableau.stdWord_filter_knuthReadingWord_standardize`);
* for two tableaux with the same content, the restrictions of the standardizations to the labels in
  `[N_k, N_l)` are jeu de taquin equivalent exactly when the restrictions of the tableaux to the
  letters in `[k, l)` are
  (`TauCeti.SkewSemistandardYoungTableau.jdtEquiv_restrict_standardize_iff`).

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
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← count_knuthReadingWord]
      generalize T.knuthReadingWord = w
      induction w <;> grind
  rw [T.knuthReadingWord_toSemistandard_standardize, hsum, hsum, stdWord_filter_stdWord]

/-- **Jeu de taquin equivalence of blocks of the standardizations**: let `S` and `T` have the same
content, and let `m` and `n` be the numbers of their entries less than `k` and less than `l`. The
restrictions of their standardizations to the labels in `[m, n)` are jeu de taquin equivalent
exactly when the restrictions of `S` and `T` to the letters in `[k, l)` are. -/
theorem jdtEquiv_restrict_standardize_iff {inner' outer' : YoungDiagram}
    {S : SkewSemistandardYoungTableau inner outer} {T : SkewSemistandardYoungTableau inner' outer'}
    (h : S.content = T.content) {k l m n : ℕ} (hkl : k ≤ l) (hmn : m ≤ n)
    (hm : ∑ i ∈ Finset.range k, S.content i = m) (hn : ∑ i ∈ Finset.range l, S.content i = n) :
    JdtEquiv ⟨_, _, S.standardize.toSemistandard.restrict hmn rfl rfl⟩
        ⟨_, _, T.standardize.toSemistandard.restrict hmn rfl rfl⟩ ↔
      JdtEquiv ⟨_, _, S.restrict hkl rfl rfl⟩ ⟨_, _, T.restrict hkl rfl rfl⟩ := by
  subst hm hn
  have hstd : S.standardize.toSemistandard.content = T.standardize.toSemistandard.content := by
    ext k
    rw [SkewStandardYoungTableau.content_toSemistandard,
      SkewStandardYoungTableau.content_toSemistandard, ← S.sum_content, ← T.sum_content, h]
  simp only [jdtEquiv_iff_knuthEquiv, knuthReadingWord_restrict]
  rw [← ((knuthReadingWord_perm_iff.mpr hstd).filter _).knuthEquiv_stdWord_iff,
    ← ((knuthReadingWord_perm_iff.mpr h).filter _).knuthEquiv_stdWord_iff,
    S.stdWord_filter_knuthReadingWord_standardize, h,
    T.stdWord_filter_knuthReadingWord_standardize]

end SkewSemistandardYoungTableau

namespace SkewStandardYoungTableau

open SkewSemistandardYoungTableau

/-- The block containing the label `m` when the labels are cut into consecutive blocks of `c 0`,
`c 1`, … labels: the least `k` with `m < c 0 + ⋯ + c k`, for `m < c 0 + c 1 + ⋯`. -/
private def blockIndex (c : ℕ →₀ ℕ) (m : ℕ) : ℕ :=
  Nat.find (p := fun k => m < ∑ i ∈ Finset.range (k + 1), c i ∨
      c.degree ≤ ∑ i ∈ Finset.range k, c i) <| by
    obtain ⟨n, hn⟩ := c.support.exists_nat_subset_range
    exact ⟨n, .inr (c.degree_apply ▸ Finset.sum_le_sum_of_subset hn)⟩

private theorem monotone_blockIndex (c : ℕ →₀ ℕ) : Monotone (blockIndex c) := fun _ _ h =>
  Nat.find_mono fun _ hk => hk.imp_left h.trans_lt

private theorem blockIndex_lt_iff {c : ℕ →₀ ℕ} {m k : ℕ} (hm : m < c.degree) :
    blockIndex c m < k ↔ m < ∑ i ∈ Finset.range k, c i := by
  have hmono {a b : ℕ} (hab : a ≤ b) : ∑ i ∈ Finset.range a, c i ≤ ∑ i ∈ Finset.range b, c i :=
    Finset.sum_mono_set _ (Finset.range_mono hab)
  rw [blockIndex, Nat.find_lt_iff]
  constructor
  · rintro ⟨j, hj, h | h⟩
    · exact h.trans_le (hmono hj)
    · exact (hm.trans_le h).trans_le (hmono hj.le)
  · intro h
    obtain _ | k := k
    · simp at h
    · exact ⟨k, k.lt_succ_self, .inl h⟩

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
      (he : blockIndex c (T a) = blockIndex c (T b)) : a.val.2 < b.val.2 := by
    by_contra! hle
    rcases le_or_gt b.val.1 a.val.1 with h₁ | h₁
    · exact (T.strictMono.monotone (show b ≤ a from Prod.mk_le_mk.mpr ⟨h₁, hle⟩)).not_gt hab
    -- Otherwise `b` is read before `a`, and the labels of their common block increase.
    have hmem (x : ↥(outer.cells \ inner.cells)) (hx : blockIndex c (T x) = blockIndex c (T b)) :
        (T x : ℕ) ∈ Set.Ico (∑ i ∈ Finset.range (blockIndex c (T b)), c i)
          (∑ i ∈ Finset.range (blockIndex c (T b) + 1), c i) := by
      rw [Set.mem_Ico, ← not_lt, ← blockIndex_lt_iff (hlt x), ← blockIndex_lt_iff (hlt x)]
      omega
    have hba := rel_of_pairwise_knuthReadingWord
      (pairwise_filter.mp (h (blockIndex c (T b))).pairwise) b.property a.property h₁
    simp only [toSemistandard_apply, decide_eq_true_eq] at hba
    exact (hba (hmem b rfl) (hmem a he)).not_gt hab
  let L := T.destandardize (blockIndex c) (monotone_blockIndex c) hT
  refine ⟨L, ?_, standardize_destandardize⟩
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, L.content i = ∑ i ∈ Finset.range k, c i := by
    have hle : ∑ i ∈ Finset.range k, c i ≤ outer.card - inner.card := by
      rw [← hc, Finsupp.degree_apply]
      exact Finset.sum_le_sum_of_ne_zero fun i _ hi => Finsupp.mem_support_iff.mpr hi
    have hcells : {x ∈ outer.cells \ inner.cells | L x.1 x.2 < k} =
        {x ∈ outer.cells \ inner.cells |
          T.toSemistandard x.1 x.2 < ∑ i ∈ Finset.range k, c i} :=
      Finset.filter_congr fun x hx => by
        rw [destandardize_apply ⟨x, hx⟩, toSemistandard_apply _ ⟨x, hx⟩, blockIndex_lt_iff (hlt _)]
    rw [SkewSemistandardYoungTableau.sum_content_eq_card_filter, hcells,
      ← SkewSemistandardYoungTableau.sum_content_eq_card_filter]
    simp only [content_toSemistandard]
    rw [Finset.sum_congr rfl fun i hi => ite_eq_left ((Finset.mem_range.mp hi).trans_le hle)]
    simp
  ext k
  simpa [Finset.sum_range_succ, hsum k] using hsum (k + 1)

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
    have hm := hlt.trans_eq S.sum_content.symm
    have h₁ := blockIndex_lt_iff (k := blockIndex S.content (outer.card - inner.card)) hm
    have h₂ := blockIndex_lt_iff (k := blockIndex S.content (outer.card - inner.card) + 1) hm
    have := (h (blockIndex S.content (outer.card - inner.card))).perm.mem_iff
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
