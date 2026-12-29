/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.Schensted.KnuthEquiv
public import TauCeti.Combinatorics.Young.Schensted.Shape

import TauCeti.Data.Multiset.Count.LE

/-!
# The shape of the insertion tableau of a word

The insertion tableau of a word over a linear order has a Young diagram as its shape,
`List.wordShape`. Its size is the length of the word, and appending a letter to the word adds one
cell to it (`List.isAddable_wordShape`, `List.wordShape_append_singleton`). The insertion tableau
of the subword formed by the letters in a lower set, for instance those below a bound, consists of
the entries of the insertion tableau of the word in this set, which gives the row lengths of its
shape (`List.rowLen_wordShape_filter`). The shapes of the subwords of the letters at most `a`, for
all `a`, determine the word up to Knuth equivalence
(`List.knuthEquiv_iff_forall_wordShape_filter_le_eq`).

## Main definitions

* `List.wordShape`: the shape of the insertion tableau of a word.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 4.1.
* Axiom Math, *Stanley's Enumerative Combinatorics formalized in Lean 4*
  (https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0), by Colin Defant.
  `List.rowLen_wordShape_filter` corresponds to
  `EnumerativeCombinatorics.shapeBelow_insertWord_filter` in
  `EnumerativeCombinatorics/YoungTableau/GrowthDiagram/RowInsertion.lean`, for words over any
  linear order and any lower set.
-/

public section

namespace List

open TauCeti

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The shape of the insertion tableau of a word. -/
def wordShape (w : List α) : YoungDiagram :=
  tableauShape (robinsonSchensted w).1 (isTableauRows_robinsonSchensted_fst w)

/-- The shape of a word is the shape of the rows of its insertion tableau. -/
theorem wordShape_def (w : List α) :
    w.wordShape = tableauShape (robinsonSchensted w).1 (isTableauRows_robinsonSchensted_fst w) :=
  (rfl)

/-- The row lengths of the shape of a word are the lengths of the rows of its insertion
tableau. -/
@[simp]
theorem rowLens_wordShape (w : List α) :
    w.wordShape.rowLens = (robinsonSchensted w).1.map length :=
  rowLens_tableauShape _ _

/-- Row `r` of the shape of a word is as long as row `r` of its insertion tableau, rows beyond the
last one being read as empty. -/
@[simp]
theorem rowLen_wordShape (w : List α) (r : ℕ) :
    w.wordShape.rowLen r = ((robinsonSchensted w).1.getD r []).length := by
  rw [← YoungDiagram.getD_rowLens, rowLens_wordShape]
  exact getD_map _ [] length

/-- The shape of a word has as many cells as the word has letters. -/
@[simp]
theorem card_wordShape (w : List α) : w.wordShape.card = w.length :=
  (card_tableauShape _ _).trans (flatten_robinsonSchensted_fst_perm w).length_eq

/-- The shape of the empty word is the empty diagram. -/
@[simp]
theorem wordShape_nil : ([] : List α).wordShape = ⊥ :=
  YoungDiagram.rowLen_injective <| funext fun r => by simp [rowLen_wordShape]

/-- Relabelling the letters by a monotone map does not change the shape of a word, as long as the
letters of each fibre occur in weakly increasing order. -/
theorem wordShape_map {f : α → β} (hf : Monotone f) {w : List α}
    (hw : w.Pairwise fun a b => f a = f b → a ≤ b) : (w.map f).wordShape = w.wordShape :=
  YoungDiagram.rowLen_injective <| funext fun r => by
    rw [rowLen_wordShape, rowLen_wordShape, length_getD_robinsonSchensted_fst,
      length_getD_robinsonSchensted_fst, robinsonSchensted_map hf hw]

/-- Relabelling the letters by a strictly monotone map does not change the shape of a word. -/
theorem wordShape_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    (w.map f).wordShape = w.wordShape :=
  wordShape_map hf.monotone (pairwise_of_forall fun _ _ h => (hf.injective h).le)

/-- Knuth equivalent words have the same shape. -/
theorem KnuthEquiv.wordShape_eq {u v : List α} (h : KnuthEquiv u v) :
    u.wordShape = v.wordShape :=
  YoungDiagram.rowLen_injective <| funext fun r => by
    rw [rowLen_wordShape, rowLen_wordShape, h.robinsonSchensted_fst_eq]

/-- The shape of a word contains the shape of each of its prefixes. -/
theorem IsPrefix.wordShape_le {u v : List α} (h : u <+: v) : u.wordShape ≤ v.wordShape := by
  obtain ⟨v, rfl⟩ := h
  refine YoungDiagram.le_of_forall_rowLen_le fun r => ?_
  rw [rowLen_wordShape, rowLen_wordShape, length_getD_robinsonSchensted_fst,
    length_getD_robinsonSchensted_fst]
  exact (robinsonSchensted_snd_prefix_append u v).sublist.count_le r

/-- Appending a letter to a word lengthens the row of its shape in which the insertion of the letter
ends. -/
theorem rowLen_wordShape_append_singleton (w : List α) (x : α) (r : ℕ) :
    (w ++ [x]).wordShape.rowLen r =
      w.wordShape.rowLen r + if r = rowInsertIndex x (robinsonSchensted w).1 then 1 else 0 := by
  rw [rowLen_wordShape, rowLen_wordShape, robinsonSchensted_append_singleton,
    length_getD_rowInsert]

private theorem isAddable_and_wordShape_append_singleton (w : List α) (x : α) :
    w.wordShape.IsAddable (rowInsertIndex x (robinsonSchensted w).1,
        w.wordShape.rowLen (rowInsertIndex x (robinsonSchensted w).1)) ∧
      (w ++ [x]).wordShape = w.wordShape.addCell (rowInsertIndex x (robinsonSchensted w).1,
        w.wordShape.rowLen (rowInsertIndex x (robinsonSchensted w).1)) :=
  YoungDiagram.isAddable_and_eq_addCell_iff.mpr (rowLen_wordShape_append_singleton w x)

/-- The cell added to the insertion tableau of a word by a further letter is addable to the shape of
the word. -/
theorem isAddable_wordShape (w : List α) (x : α) :
    w.wordShape.IsAddable (rowInsertIndex x (robinsonSchensted w).1,
      w.wordShape.rowLen (rowInsertIndex x (robinsonSchensted w).1)) :=
  (isAddable_and_wordShape_append_singleton w x).1

/-- Appending a letter to a word adds to its shape the cell in which the insertion of the letter
ends. -/
theorem wordShape_append_singleton (w : List α) (x : α) :
    (w ++ [x]).wordShape = w.wordShape.addCell (rowInsertIndex x (robinsonSchensted w).1,
      w.wordShape.rowLen (rowInsertIndex x (robinsonSchensted w).1)) :=
  (isAddable_and_wordShape_append_singleton w x).2

/-- The letters of a word in a lower set form a word whose shape has as many cells in row `r` as
row `r` of the insertion tableau of the whole word has entries in the lower set. -/
theorem rowLen_wordShape_filter {p : α → Bool} (hp : IsLowerSet {a | p a}) (w : List α) (r : ℕ) :
    (w.filter p).wordShape.rowLen r = ((robinsonSchensted w).1.getD r []).countP p := by
  rw [rowLen_wordShape, robinsonSchensted_filter_fst hp,
    (isTableauRows_robinsonSchensted_fst w).getD_filter hp, countP_eq_length_filter]

/-- **The shapes of the letters at most `a` determine a word up to Knuth equivalence**, as `a` runs
through the alphabet. -/
theorem knuthEquiv_iff_forall_wordShape_filter_le_eq {u w : List α} :
    KnuthEquiv u w ↔ ∀ a, (u.filter (· ≤ a)).wordShape = (w.filter (· ≤ a)).wordShape := by
  have hlower (a : α) : IsLowerSet {x | decide (x ≤ a) = true} := by
    simpa only [decide_eq_true_eq, Set.Iic_def] using IsLowerSet.Iic a
  refine ⟨fun h a => (h.filter (hlower a).ordConnected).wordShape_eq, fun h => ?_⟩
  have hu := isTableauRows_robinsonSchensted_fst u
  have hw := isTableauRows_robinsonSchensted_fst w
  refine knuthEquiv_of_robinsonSchensted_fst_eq (eq_of_forall_getD_eq hu.nil_notMem hw.nil_notMem
    fun r => (Multiset.coe_eq_coe.mp ?_).eq_of_sortedLE (hu.sortedLE_getD r) (hw.sortedLE_getD r))
  refine Multiset.eq_of_forall_mem_countP_ge_eq (α := αᵒᵈ) fun a _ => ?_
  have := congrArg (YoungDiagram.rowLen · r) (h a)
  simp only [rowLen_wordShape_filter (hlower a)] at this
  -- In the order dual, the elements at least `a` are those at most `a`.
  exact this

end List
