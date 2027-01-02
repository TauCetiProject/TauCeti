/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.DualRSK
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.Schensted.WordShape
import TauCeti.Combinatorics.Young.Schensted.ColumnInsertion
import TauCeti.Combinatorics.Young.Schensted.Symmetry
import TauCeti.Data.List.OfFn

/-!
# The insertion tableau of a reversed word

Reading a word backwards exchanges row insertion of its letters with column insertion, and column
insertion is dual row insertion into the list of columns. So for every word `w` the transpose of the
insertion tableau of the reversed word is obtained from the empty tableau by dual row insertion of
the letters of `w` in their order. This is the insertion tableau of the dual
Robinson--Schensted--Knuth correspondence: for a list of pairs `ws`, the insertion tableau of dual
RSK is the transpose of the ordinary insertion tableau of the bottom word of `ws` read backwards
(`List.dualRSK_fst`).

For a list of pairs whose bottom word has no repeated letters, dual RSK is ordinary RSK
(`List.Nodup.dualRSK_eq_robinsonSchenstedKnuth`). So reversing a word without repeated letters
transposes its insertion tableau (`List.Nodup.robinsonSchensted_reverse_fst`) and its shape
(`List.Nodup.wordShape_reverse`). This can fail for words with repeated letters: `0 0` is its own
reversal, and its insertion tableau is a row of two cells. It follows that reversing words without
repeated letters preserves and reflects Knuth equivalence (`List.Nodup.knuthEquiv_reverse_iff`).

The recording word of the reversal is not determined as directly, but for words without repeated
letters it depends only on the recording word of the original
(`List.Nodup.robinsonSchensted_reverse_snd_eq_iff`). Two words have the same recording word exactly
when the permutations that sort them are Knuth equivalent, and reversing the words replaces every
letter `i` of these permutations by `n - 1 - i`, which preserves the Knuth equivalence of words
without repeated letters (`List.KnuthEquiv.map_of_strictAnti`).

For a permutation `σ` of `Fin n`, the reversed word is that of `σ * Fin.revPerm`
(`Equiv.Perm.map_val_toRows_rsk_mul_revPerm`).

## References

* C. Schensted, *Longest increasing and decreasing subsequences*, Canadian Journal of Mathematics 13
  (1961), 179--191.
* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Theorem 7.23.16, for the insertion tableau and the shape of a reversed permutation.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. For permutations,
  `Equiv.Perm.map_val_toRows_rsk_mul_revPerm` and `List.Nodup.wordShape_reverse` are its
  `EnumerativeCombinatorics.rsk_permNatMatrix_mul_revPerm_fst` and
  `EnumerativeCombinatorics.rskShape_eq_transpose_rskShape_mul_revPerm` in
  `EnumerativeCombinatorics/YoungTableau/RowColumnInsertion.lean`. The proofs there compare row and
  column insertion of distinct letters; here they go through dual RSK, for which the comparison
  holds without this restriction. `List.Nodup.knuthEquiv_reverse_iff` corresponds to
  `EnumerativeCombinatorics.KnuthEquiv.reverse` in the same file, which reverses each move of a
  Knuth equivalence defined by moves of three distinct letters; here it follows from the insertion
  tableaux.
-/

public section

namespace List

open TauCeti

variable {α β : Type*} [LinearOrder β]

/-! ### Dual RSK -/

/-- **The insertion tableau of dual RSK** is the transpose of the ordinary insertion tableau of the
bottom word read backwards. -/
theorem dualRSK_fst (ws : List (α × β)) :
    (dualRSK ws).1 = (robinsonSchensted (ws.map Prod.snd).reverse).1.transpose := by
  rw [dualRSK_fst_eq_foldl, transpose_robinsonSchensted_fst_eq_foldr_dualRowInsert, foldr_reverse]

/-- The transpose of the insertion tableau of dual RSK is the ordinary insertion tableau of the
bottom word read backwards. -/
@[simp]
theorem transpose_dualRSK_fst (ws : List (α × β)) :
    (dualRSK ws).1.transpose = (robinsonSchensted (ws.map Prod.snd).reverse).1 := by
  rw [dualRSK_fst, (isTableauRows_robinsonSchensted_fst _).transpose_transpose]

/-! ### Words without repeated letters -/

/-- **Reversing a word without repeated letters transposes its insertion tableau.** -/
@[simp]
theorem Nodup.robinsonSchensted_reverse_fst {w : List β} (hw : w.Nodup) :
    (robinsonSchensted w.reverse).1 = (robinsonSchensted w).1.transpose := by
  -- Read `w` as the bottom word of a list of pairs, whose dual RSK is its RSK.
  have hsnd : (w.map (Prod.mk ())).map Prod.snd = w := by simp
  rw [← hsnd, ← transpose_dualRSK_fst,
    Nodup.dualRSK_eq_robinsonSchenstedKnuth (hsnd.symm ▸ hw), robinsonSchenstedKnuth_fst]

/-- **Reversing a word without repeated letters transposes its shape.** -/
@[simp]
theorem Nodup.wordShape_reverse {w : List β} (hw : w.Nodup) :
    w.reverse.wordShape = w.wordShape.transpose :=
  YoungDiagram.rowLen_injective <| funext fun j => by
    rw [rowLen_wordShape, YoungDiagram.rowLen_transpose, colLen_wordShape,
      hw.robinsonSchensted_reverse_fst]

/-- **A word without repeated letters is Knuth equivalent to another word exactly when the reversed
words are Knuth equivalent.** This fails for words with repeated letters: `0 1 0 ≡ 1 0 0`, but
`0 1 0` and `0 0 1` are not Knuth equivalent. -/
theorem Nodup.knuthEquiv_reverse_iff {v w : List β} (hv : v.Nodup) :
    KnuthEquiv v.reverse w.reverse ↔ KnuthEquiv v w := by
  have key {v w : List β} (hv : v.Nodup) (h : KnuthEquiv v w) :
      KnuthEquiv v.reverse w.reverse := by
    have hw : w.Nodup := h.perm.nodup_iff.mp hv
    rw [knuthEquiv_iff_robinsonSchensted_fst_eq] at h ⊢
    rw [hv.robinsonSchensted_reverse_fst, hw.robinsonSchensted_reverse_fst, h]
  exact ⟨fun h => by simpa using key (nodup_reverse.mpr hv) h, key hv⟩

/-- **Two words without repeated letters have the same recording word exactly when the reversed
words do.** The two words need not have letters in the same linear order. This fails for words with
repeated letters: `0 0` and `0 1` have the same recording word, but `0 0` and `1 0` do not. -/
theorem Nodup.robinsonSchensted_reverse_snd_eq_iff [LinearOrder α] {v : List α} {w : List β}
    (hv : v.Nodup) (hw : w.Nodup) :
    (robinsonSchensted v.reverse).2 = (robinsonSchensted w.reverse).2 ↔
      (robinsonSchensted v).2 = (robinsonSchensted w).2 := by
  have key {v : List α} {w : List β} (hv : v.Nodup) (hw : w.Nodup)
      (h : (robinsonSchensted v).2 = (robinsonSchensted w).2) :
      (robinsonSchensted v.reverse).2 = (robinsonSchensted w.reverse).2 := by
    obtain ⟨n, v, rfl⟩ : ∃ (n : ℕ) (f : Fin n → α), ofFn f = v := ⟨_, v.get, ofFn_get v⟩
    obtain ⟨m, w, rfl⟩ : ∃ (m : ℕ) (f : Fin m → β), ofFn f = w := ⟨_, w.get, ofFn_get w⟩
    obtain rfl : n = m := by simpa using congrArg length h
    rw [nodup_ofFn] at hv hw
    have hrev : (Fin.rev : Fin n → Fin n) = ⇑(Fin.revPerm : Equiv.Perm (Fin n)) := by
      ext; simp
    -- Reversing a word composes the permutation that sorts it with `Fin.rev`.
    have hsort (σ : Equiv.Perm (Fin n)) :
        ofFn ((Fin.revPerm : Equiv.Perm (Fin n))⁻¹ * σ) = (ofFn σ).map Fin.rev := by
      simp [map_ofFn, Function.comp_def]
    rw [reverse_ofFn, reverse_ofFn, robinsonSchensted_ofFn_snd_eq_iff, hrev,
      Tuple.sort_comp_perm hv, Tuple.sort_comp_perm hw, hsort, hsort]
    exact (robinsonSchensted_ofFn_snd_eq_iff.mp h).map_of_strictAnti Fin.rev_strictAnti
      (nodup_ofFn.mpr (Tuple.sort v).injective)
  exact ⟨fun h => by simpa using key (nodup_reverse.mpr hv) (nodup_reverse.mpr hw) h, key hv hw⟩

end List

/-! ### Permutations -/

namespace Equiv.Perm

open List TauCeti

/-- **Reversing a permutation transposes its insertion tableau**: the rows of the insertion tableau
of `σ * Fin.revPerm`, whose word is that of `σ` read backwards, are the columns of the insertion
tableau of `σ`. The entries are compared through their values because their types depend on the
shape. -/
theorem map_val_toRows_rsk_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (TauCeti.rsk n (σ * Fin.revPerm)).2.1.toRows.map (map Fin.val) =
      ((TauCeti.rsk n σ).2.1.toRows.map (map Fin.val)).transpose := by
  rw [map_val_toRows_rsk_apply, map_val_toRows_rsk_apply, ofFn_mul_revPerm,
    (nodup_ofFn.mpr σ.injective).robinsonSchensted_reverse_fst, transpose_map]

end Equiv.Perm
