/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Rectification
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.SkewTableau.Slide.Antidiagonal
import TauCeti.Combinatorics.Young.StandardTableau.Skew.Blocks
import TauCeti.Data.List.Map

/-!
# The Littlewood--Richardson condition on windows of labels

Let `ν` be a Young diagram, let `N_i = ν_0 + ⋯ + ν_(i-1)`, and let `P_ν` be the row-superstandard
tableau of shape `ν`, which numbers the cells of `ν` row by row. So the labels of row `i` of `P_ν`
are those in `[N_i, N_(i+1))`. Write `T|_[a, b)` for the restriction of a tableau to the labels in
`[a, b)`.

Let `L` be a semistandard skew tableau of content `ν` with standardization `st L`. The lattice
condition on the reading word of `L` is a condition on each pair of consecutive letters `i` and
`i + 1`, and it can be read off from the labels of `st L` in the *window* `[N_i, N_(i+2))`: **every
prefix of the reading word of `L` contains `i` at least as often as `i + 1` exactly when
`(st L)|_[N_i, N_(i+2))` and `P_ν|_[N_i, N_(i+2))` are jeu de taquin equivalent**
(`TauCeti.SkewSemistandardYoungTableau.jdtEquiv_restrict_standardize_rowSuperstandard_iff`).

It follows that a standard tableau `T` of shape `λ / μ`, where `|λ| ≤ |μ| + |ν|`, is the
standardization of a Littlewood--Richardson tableau of content `ν` exactly when `T|_[N_i, N_(i+2))`
and `P_ν|_[N_i, N_(i+2))` are jeu de taquin equivalent for every row `i` of `ν`
(`TauCeti.SkewStandardYoungTableau.exists_lrTableau_standardize_eq_iff`). If `ν` has at least two
rows, then the condition for the last row follows from the others
(`TauCeti.SkewStandardYoungTableau.exists_lrTableau_standardize_eq_iff_of_two_le`). If `ν` has one
row, then it cannot be omitted in general: for `ν = (2)` the column with the labels `0` and `1` is
not the standardization of a tableau with two entries `0`.

## Main results

* `List.Perm.knuthEquiv_of_isLatticeWord_reverse`: words with the same letters whose reverses are
  lattice words are Knuth equivalent.
* `TauCeti.SkewSemistandardYoungTableau.jdtEquiv_restrict_standardize_rowSuperstandard_iff`: the
  lattice condition on two consecutive letters as a condition on a window.
* `TauCeti.SkewStandardYoungTableau.exists_lrTableau_standardize_eq_iff`,
  `TauCeti.SkewStandardYoungTableau.exists_lrTableau_standardize_eq_iff_of_two_le`: recognition of
  the standardizations of Littlewood--Richardson tableaux.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Lemma A1.3.6 and its proof, pp. 433--434. There the condition is not
  imposed for the last row of `ν`, and no condition on the size is stated. The latter is needed as
  well: for `ν = (1, 1)` the column with the labels `0`, `1`, `2` satisfies the condition on the
  windows. Both points are made in the source of the second theorem below.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The two theorems are
  `EnumerativeCombinatorics.jdtEquiv_restrictEntries_standardization_iff` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/LatticeWindow.lean` and
  `EnumerativeCombinatorics.exists_isLRTableau_standardization_iff_jdtEquiv_restrictEntries` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/LRTableauCount.lean`. The proof of
  the second follows the source. The proof of the first is different: the source compares the two
  words of a window by explicit Knuth moves and by their longest increasing subsequences. Here the
  labels of a window are first replaced by the letters `i` and `i + 1` of the semistandard tableaux
  from which they arise, and these letters by `0` and `1`. For `P_ν` the reverse of the resulting
  word is a lattice word. For `L` this holds exactly when the condition on the prefixes does, and
  then the two words have the same letters and reverses that are lattice words, so they are Knuth
  equivalent.
-/

public section

open TauCeti

namespace List

/-- **The words with given letters whose reverses are lattice words lie in one Knuth class.** -/
theorem Perm.knuthEquiv_of_isLatticeWord_reverse {u v : List ℕ} (h : u.Perm v)
    (hu : u.reverse.IsLatticeWord) (hv : v.reverse.IsLatticeWord) : KnuthEquiv u v := by
  -- The numbers of letters `0`, `1`, … in `u` are the row lengths of a Young diagram `ν`, and the
  -- antidiagonal tableaux of both words rectify to the highest-weight tableau of shape `ν`.
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset u.toFinset
  obtain ⟨ν, hν⟩ := YoungDiagram.exists_rowLen_eq (g := fun k => u.count k)
    (by simpa only [count_reverse] using hu.antitone_count)
    (count_eq_zero.mpr (by simpa using hn))
  have key {w : List ℕ} (hw : u.Perm w) (hl : w.reverse.IsLatticeWord) :
      w.antidiagonalTableau.rectify = ⟨ν, (LRTableau.highestWeight ν).val⟩ :=
    SkewSemistandardYoungTableau.rectify_eq_highestWeight_iff.mpr
      ⟨funext fun k => by simp [hν, hw.count_eq], by simpa using hl⟩
  rw [← jdtEquiv_antidiagonalTableau_iff, SkewSemistandardYoungTableau.jdtEquiv_iff_rectify_eq]
  exact (key .rfl hu).trans (key h hv).symm

/-- **The ballot condition on two consecutive letters in terms of Knuth classes**: let `u` and `v`
contain each of the letters `i` and `i + 1` equally often, and suppose that every suffix of `v`
contains `i` at least as often as `i + 1`. Then every suffix of `u` does so as well exactly when the
subwords of `u` and `v` formed by the letters `i` and `i + 1` are Knuth equivalent. The suffixes are
expressed as the prefixes of the reversed words. -/
theorem Perm.knuthEquiv_filter_Ico_iff {u v : List ℕ} {i : ℕ}
    (h : (u.filter (· ∈ Set.Ico i (i + 2))).Perm (v.filter (· ∈ Set.Ico i (i + 2))))
    (hv : ∀ p, p <+: v.reverse → p.count (i + 1) ≤ p.count i) :
    KnuthEquiv (u.filter (· ∈ Set.Ico i (i + 2))) (v.filter (· ∈ Set.Ico i (i + 2))) ↔
      ∀ p, p <+: u.reverse → p.count (i + 1) ≤ p.count i := by
  rw [← isLatticeWord_map_sub_filter_iff, filter_reverse, map_reverse] at hv ⊢
  constructor
  · intro hk
    refine (hk.map_of_pairwise (f := (· - i)) (fun a b hab => Nat.sub_le_sub_right hab i)
      (pairwise_of_forall_mem_list fun a ha b hb => ?_)).isLatticeWord_reverse_iff.mpr hv
    simp only [mem_filter, Set.mem_Ico, decide_eq_true_eq] at ha hb
    omega
  · intro hu
    have hmap (w : List ℕ) : ((w.filter (· ∈ Set.Ico i (i + 2))).map (· - i)).map (· + i) =
        w.filter (· ∈ Set.Ico i (i + 2)) :=
      map_add_map_tsub fun a ha => by
        simp only [mem_filter, Set.mem_Ico, decide_eq_true_eq] at ha
        exact ha.2.1
    simpa only [hmap] using
      ((h.map _).knuthEquiv_of_isLatticeWord_reverse hu hv).map
        (f := (· + i)) fun a b hab => Nat.add_lt_add_right hab i

end List

namespace TauCeti

open List

variable {inner outer ν : YoungDiagram}

/-- **The lattice condition on two consecutive letters is a condition on a window of labels**: let
`L` have content `ν`, and let `N_i = ν_0 + ⋯ + ν_(i-1)`. Every prefix of the reading word of `L`
contains `i` at least as often as `i + 1` exactly when the restriction of the standardization of `L`
to the labels in `[N_i, N_(i+2))` is jeu de taquin equivalent to that of the row-superstandard
tableau of shape `ν`, which consists of the rows `i` and `i + 1` of the latter. -/
theorem SkewSemistandardYoungTableau.jdtEquiv_restrict_standardize_rowSuperstandard_iff
    {L : SkewSemistandardYoungTableau inner outer} (hL : ⇑L.content = ν.rowLen) (i : ℕ) :
    JdtEquiv
        ⟨_, _, L.standardize.toSemistandard.restrict
          (Finset.sum_mono_set ν.rowLen (Finset.range_mono (Nat.le_add_right i 2))) rfl rfl⟩
        ⟨_, _, ((SkewStandardYoungTableau.botEquiv ν).symm
          (StandardYoungTableau.rowSuperstandard ν)).toSemistandard.restrict
            (Finset.sum_mono_set ν.rowLen (Finset.range_mono (Nat.le_add_right i 2))) rfl rfl⟩ ↔
      ∀ p, p <+: L.readingWord → p.count (i + 1) ≤ p.count i := by
  obtain ⟨hHW, hlat⟩ := (LRTableau.highestWeight ν).property
  have hc : L.content = (LRTableau.highestWeight ν).val.content :=
    DFunLike.coe_injective (hL.trans hHW.symm)
  rw [← LRTableau.standardize_highestWeight,
    jdtEquiv_restrict_standardize_iff hc (Nat.le_add_right i 2) _ (by rw [hL]) (by rw [hL]),
    jdtEquiv_iff_knuthEquiv, knuthReadingWord_restrict, knuthReadingWord_restrict,
    ((knuthReadingWord_perm_iff.mpr hc).filter _).knuthEquiv_filter_Ico_iff
      (by simpa using fun p hp => isLatticeWord_iff.mp hlat p hp i), reverse_knuthReadingWord]

namespace SkewStandardYoungTableau

open SkewSemistandardYoungTableau

/-- **Recognition of the standardizations of Littlewood--Richardson tableaux**: let
`|outer| ≤ |inner| + |ν|` and `N_i = ν_0 + ⋯ + ν_(i-1)`. A standard tableau `T` of shape
`outer / inner` is the standardization of a Littlewood--Richardson tableau of content `ν` exactly
when, for every row `i` of `ν`, the restriction of `T` to the labels in `[N_i, N_(i+2))` is jeu de
taquin equivalent to that of the row-superstandard tableau of shape `ν`. -/
theorem exists_lrTableau_standardize_eq_iff (T : SkewStandardYoungTableau inner outer)
    (hcard : outer.card ≤ inner.card + ν.card) :
    (∃ L : LRTableau inner outer ν, L.val.standardize = T) ↔
      ∀ i < ν.colLen 0, JdtEquiv
        ⟨_, _, T.toSemistandard.restrict
          (Finset.sum_mono_set ν.rowLen (Finset.range_mono (Nat.le_add_right i 2))) rfl rfl⟩
        ⟨_, _, ((botEquiv ν).symm
          (StandardYoungTableau.rowSuperstandard ν)).toSemistandard.restrict
            (Finset.sum_mono_set ν.rowLen (Finset.range_mono (Nat.le_add_right i 2))) rfl rfl⟩ := by
  constructor
  · rintro ⟨L, rfl⟩ i -
    exact (jdtEquiv_restrict_standardize_rowSuperstandard_iff L.property.1 i).mpr fun p hp =>
      isLatticeWord_iff.mp L.property.2 p hp i
  intro h
  obtain ⟨L, hL, rfl⟩ := (T.exists_content_eq_standardize_eq_iff_knuthEquiv
    (S := (LRTableau.highestWeight ν).val) (by simpa [YoungDiagram.card, add_comm] using hcard)).mpr
    fun k => by
      rw [(LRTableau.highestWeight ν).property.1, LRTableau.standardize_highestWeight]
      by_cases hk : k < ν.colLen 0
      · -- The labels of row `k` of the row-superstandard tableau lie in window `k`.
        have hw := h k hk
        rw [jdtEquiv_iff_knuthEquiv] at hw
        simp only [knuthReadingWord_restrict] at hw
        exact hw.filter_mem_of_subset Set.ordConnected_Ico (Set.Ico_subset_Ico_right
          (Finset.sum_mono_set ν.rowLen (Finset.range_mono (k + 1).le_succ)))
      · rw [Finset.sum_range_succ, ν.rowLen_eq_zero_iff.mpr (not_lt.mp hk), add_zero]
        simp [KnuthEquiv.refl]
  replace hL : ⇑L.content = ν.rowLen := hL ▸ (LRTableau.highestWeight ν).property.1
  refine ⟨⟨L, hL, isLatticeWord_iff.mpr fun p hp i => ?_⟩, rfl⟩
  by_cases hi : i < ν.colLen 0
  · exact (jdtEquiv_restrict_standardize_rowSuperstandard_iff hL i).mp (h i hi) p hp
  · have hcount := hp.count_le (i + 1)
    rw [count_readingWord, hL, ν.rowLen_eq_zero_iff.mpr (by omega)] at hcount
    omega

/-- **Recognition of the standardizations of Littlewood--Richardson tableaux for a diagram with at
least two rows**: in
`TauCeti.SkewStandardYoungTableau.exists_lrTableau_standardize_eq_iff` the condition for the last
row of `ν` may be omitted if `ν` has at least two rows. -/
theorem exists_lrTableau_standardize_eq_iff_of_two_le (T : SkewStandardYoungTableau inner outer)
    (hcard : outer.card ≤ inner.card + ν.card) (hν : 2 ≤ ν.colLen 0) :
    (∃ L : LRTableau inner outer ν, L.val.standardize = T) ↔
      ∀ i, i + 1 < ν.colLen 0 → JdtEquiv
        ⟨_, _, T.toSemistandard.restrict
          (Finset.sum_mono_set ν.rowLen (Finset.range_mono (Nat.le_add_right i 2))) rfl rfl⟩
        ⟨_, _, ((botEquiv ν).symm
          (StandardYoungTableau.rowSuperstandard ν)).toSemistandard.restrict
            (Finset.sum_mono_set ν.rowLen (Finset.range_mono (Nat.le_add_right i 2))) rfl rfl⟩ := by
  rw [T.exists_lrTableau_standardize_eq_iff hcard]
  refine ⟨fun h i hi => h i (by omega), fun h i hi => ?_⟩
  by_cases hi' : i + 1 < ν.colLen 0
  · exact h i hi'
  -- The window of the last row is contained in that of the row above it.
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hw := h i hi
  rw [jdtEquiv_iff_knuthEquiv] at hw ⊢
  simp only [knuthReadingWord_restrict] at hw ⊢
  have hlast : ν.rowLen (i + 2) = 0 := ν.rowLen_eq_zero_iff.mpr (by omega)
  refine hw.filter_mem_of_subset Set.ordConnected_Ico (Set.Ico_subset_Ico
    (Finset.sum_mono_set ν.rowLen (Finset.range_mono i.le_succ)) ?_)
  rw [Finset.sum_range_succ _ (i + 2), hlast, add_zero]

end SkewStandardYoungTableau

end TauCeti
