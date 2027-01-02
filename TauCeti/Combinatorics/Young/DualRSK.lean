/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.KnuthCorrespondence
public import TauCeti.Combinatorics.Young.Schensted.Transpose
import TauCeti.Combinatorics.Young.Schensted.KnuthEquiv
import TauCeti.Order.Prod

/-!
# The dual Robinson--Schensted--Knuth correspondence

The dual Robinson--Schensted--Knuth correspondence, **dual RSK**, applies to the `0`-`1` matrices of
finite support, with rows and columns indexed by linear orders. Such a matrix is the same thing as
its two-line array: the list of the pairs `(u₁, v₁), (u₂, v₂), …, (uₙ, vₙ)` of indices of its
nonzero entries, strictly increasing in the lexicographic order. The bottom letters `v₁, v₂, …, vₙ`
are inserted one after another into the empty tableau by dual row insertion
(`TauCeti.dualRowInsert`), giving the **insertion tableau** `P`, and the top letter `uₖ` is recorded
at the end of the row in which the insertion of `vₖ` adds its new cell, giving the **recording
tableau** `Q`. The two have the same shape, `P` has the bottom letters as entries and `Q` the top
letters. The transpose of `P` is a semistandard tableau, for any list of pairs, and `Q` is one for
the two-line array of a `0`-`1` matrix. The last statement fails without strict increase: the
recording tableau of `(0, 0), (0, 0)` has the entry `0` twice in one column.

The properties of the recording tableau are deduced from those of the ordinary correspondence
`TauCeti.robinsonSchenstedKnuth`. Dual row insertion treats equal letters as row insertion treats
letters that strictly decrease in the order of their insertion. So if a list of pairs is obtained by
applying a monotone map to bottom letters, and letters with equal images strictly decrease along the
list, then its tableaux under dual RSK are the images of the tableaux of the original list under RSK
(`List.dualRSK_map_eq_map_robinsonSchenstedKnuth`). Every list of pairs is of this form.

Dual RSK is a bijection from the two-line arrays of `0`-`1` matrices onto the pairs of a dual
tableau (`List.IsDualTableauRows`: strictly increasing rows and weakly increasing columns) and a
tableau of the same shape. This too is deduced from the ordinary correspondence.
Replacing every entry `v` of a dual tableau by the pair `(v, i)`, for `i` its row, gives a tableau.
A list of pairs which has this tableau as insertion tableau under RSK has bottom letters `(v, i)`
which strictly decrease as long as `v` is the same, since Knuth equivalence preserves this property
(`List.KnuthEquiv.pairwise_map_eq_imp_lt_iff`); so dual RSK recovers the dual tableau after `i` is
forgotten. The inverse can be computed step by step: the last new cell is at the end of the highest
row of the recording tableau that ends in its largest entry, and reverse dual row insertion from
this cell (`TauCeti.reverseDualRowInsert`) undoes the last step.

## Main definitions

* `List.dualRSK`: the insertion and recording tableaux of a list of pairs under dual RSK.
* `List.dualRSKEquiv`: dual RSK as a bijection from the two-line arrays of `0`-`1` matrices onto the
  pairs of a dual tableau and a tableau of the same shape.

## Main statements

* `List.isTableauRows_transpose_dualRSK_fst`: the transpose of the insertion tableau is a tableau.
* `List.SortedLT.isTableauRows_dualRSK_snd`: the recording tableau is a tableau, for a list of pairs
  that strictly increases in the lexicographic order.
* `List.length_getD_dualRSK_fst`: the two tableaux have the same shape.
* `List.flatten_dualRSK_fst_perm` and `List.flatten_dualRSK_snd_perm`: the entries of the
  insertion and recording tableaux are the bottom and the top letters.
* `List.dualRSK_map_eq_map_robinsonSchenstedKnuth`: dual RSK as RSK before a relabelling.
* `List.Nodup.dualRSK_eq_robinsonSchenstedKnuth`: dual RSK is RSK if the bottom letters are
  distinct.
* `List.dualRSK_map`: dual RSK commutes with relabelling the top letters, and the bottom letters
  by a monotone map, provided that bottom letters with the same image occur in weakly decreasing
  order.
* `List.dualRSK_injOn` and `List.bijOn_dualRSK`: dual RSK is injective on the lists of pairs that
  strictly increase in the lexicographic order, and, for top letters in a linear order, it is a
  bijection from these lists onto the pairs of a dual tableau and a tableau of the same shape.
* `List.SortedLT.getLast?_getD_dualRSK_snd`: the row of the last new cell, read off the recording
  tableau, for a list of pairs that strictly increases in the lexicographic order.
* `List.reverseDualRowInsert_dualRSK_append_singleton_fst` and
  `List.dropLastOfRow_dualRSK_append_singleton_snd`: undoing the last step from that row.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Section 7.14, Theorem 7.14.2.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. For natural letters, `List.dualRSK` is
  its `EnumerativeCombinatorics.rskStarList` in `EnumerativeCombinatorics/Definitions.lean`,
  `List.isDualTableauRows_dualRSK_fst` is its `EnumerativeCombinatorics.isDualRows_rskListBy` and
  `List.SortedLT.isTableauRows_dualRSK_snd` and, for strictly increasing lists,
  `List.length_getD_dualRSK_fst` are contained in its `EnumerativeCombinatorics.forward_all`,
  both in `EnumerativeCombinatorics/YoungTableau/DualRSK/Bijection.lean`, and the statements about
  the entries are its `EnumerativeCombinatorics.flatten_rskListBy_perm` in
  `EnumerativeCombinatorics/YoungTableau/DualRSK/Content.lean`. `List.bijOn_dualRSK` combines
  `EnumerativeCombinatorics.forward_all` with its `EnumerativeCombinatorics.eq_of_rskListBy_eq` and
  `EnumerativeCombinatorics.exists_rskListBy_eq`, in the same file `Bijection.lean`; for matrices
  and tableaux of given shape this is its `EnumerativeCombinatorics.rskStar_bijective` in
  `EnumerativeCombinatorics/YoungTableau/DualRSK.lean`. `List.SortedLT.getLast?_getD_dualRSK_snd`
  locates the last new cell by its row, where its `EnumerativeCombinatorics.forwardInv_snoc`, also
  in `Bijection.lean`, does so by its column. There the recording tableau is studied
  through the columns of successive new cells, and the bijection is proved by undoing one step at a
  time; here both are deduced from the ordinary correspondence.
-/

public section

namespace List

open TauCeti

variable {α β : Type*} [LinearOrder β]

/-- **Dual RSK** of a list of pairs `(u₁, v₁), …, (uₙ, vₙ)`: the rows of the insertion tableau,
obtained from the empty one by dual row insertion of `v₁, v₂, …, vₙ` one after another, together
with the rows of the recording tableau, obtained by appending `uₖ` at the end of the row in which
the insertion of `vₖ` adds its new cell. -/
def dualRSK (ws : List (α × β)) : List (List β) × List (List α) :=
  ws.foldl (fun p w => (dualRowInsert w.2 p.1, appendToRow w.1 (dualRowInsertIndex w.2 p.1) p.2))
    ([], [])

/-- The empty list of pairs has two empty tableaux. -/
@[simp]
theorem dualRSK_nil : dualRSK ([] : List (α × β)) = ([], []) := (rfl)

/-- Appending a pair `w` inserts `w.2` into the insertion tableau by dual row insertion, and appends
`w.1` to the row of the recording tableau in which the new cell lies. -/
@[simp]
theorem dualRSK_append_singleton (ws : List (α × β)) (w : α × β) :
    dualRSK (ws ++ [w]) =
      (dualRowInsert w.2 (dualRSK ws).1,
        appendToRow w.1 (dualRowInsertIndex w.2 (dualRSK ws).1) (dualRSK ws).2) := by
  simp [dualRSK]

/-- The insertion tableau of dual RSK depends only on the bottom letters: it is obtained by dual row
insertion of these letters, one after another, into the empty tableau. -/
theorem dualRSK_fst_eq_foldl (ws : List (α × β)) :
    (dualRSK ws).1 = (ws.map Prod.snd).foldl (fun T x => dualRowInsert x T) [] := by
  rw [dualRSK, foldl_map]
  exact (foldl_hom Prod.fst fun _ _ => rfl).symm

/-- The insertion tableau of dual RSK is a dual tableau: its rows strictly increase and its columns
weakly increase. -/
theorem isDualTableauRows_dualRSK_fst (ws : List (α × β)) :
    (dualRSK ws).1.IsDualTableauRows := by
  induction ws using reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    rw [dualRSK_append_singleton]
    exact ih.dualRowInsert w.2

/-- **The transpose of the insertion tableau of dual RSK is a tableau.** -/
theorem isTableauRows_transpose_dualRSK_fst (ws : List (α × β)) :
    (dualRSK ws).1.transpose.IsTableauRows :=
  (isDualTableauRows_dualRSK_fst ws).transpose

section Relabelling

variable {γ : Type*} [LinearOrder γ] {f : γ → β}

/-- The letters of each fibre of a monotone map `f` to a partial order strictly decrease along the
bottom word of a list of pairs exactly when they strictly decrease along the reading word of its
insertion tableau under RSK. -/
private theorem pairwise_rowsKnuthReadingWord_robinsonSchenstedKnuth_fst {β : Type*}
    [PartialOrder β] {f : γ → β} (hf : Monotone f) {ws : List (α × γ)} :
    ((robinsonSchenstedKnuth ws).1.rowsKnuthReadingWord.Pairwise fun a b => f a = f b → b < a) ↔
      (ws.map Prod.snd).Pairwise fun a b => f a = f b → b < a := by
  rw [robinsonSchenstedKnuth_fst]
  exact ((knuthEquiv_rowsKnuthReadingWord_robinsonSchensted _).pairwise_map_eq_imp_lt_iff hf).symm

/-- One step of `List.dualRSK_map_eq_map_robinsonSchenstedKnuth`: dual insertion of the next bottom
letter after the relabelling is insertion before it, with the new cell in the same row. -/
private theorem dualRowInsert_map_robinsonSchenstedKnuth_fst (hf : Monotone f)
    {ws : List (α × γ)} {c : γ}
    (h : (ws.map Prod.snd ++ [c]).Pairwise fun a b => f a = f b → b < a) :
    dualRowInsert (f c) ((robinsonSchenstedKnuth ws).1.map (map f)) =
        (rowInsert c (robinsonSchenstedKnuth ws).1).map (map f) ∧
      dualRowInsertIndex (f c) ((robinsonSchenstedKnuth ws).1.map (map f)) =
        rowInsertIndex c (robinsonSchenstedKnuth ws).1 := by
  obtain ⟨hws, -, hc⟩ := pairwise_append.mp h
  exact dualRowInsert_map_eq_map_rowInsert hf (pairwise_rowsKnuthReadingWord.mp
      ((pairwise_rowsKnuthReadingWord_robinsonSchenstedKnuth_fst hf).mpr hws)).2
    fun row hrow a ha => hc a ((flatten_robinsonSchenstedKnuth_fst_perm ws).subset
      (mem_flatten_of_mem hrow ha)) c (mem_singleton_self c)

/-- **Dual RSK is RSK before a relabelling** of the top letters by any map `g` and of the bottom
letters by a monotone map `f`, as long as the bottom letters of each fibre of `f` occur in strictly
decreasing order. -/
theorem dualRSK_map_eq_map_robinsonSchenstedKnuth {δ : Type*} (g : α → δ) (hf : Monotone f)
    {ws : List (α × γ)} (hws : (ws.map Prod.snd).Pairwise fun a b => f a = f b → b < a) :
    dualRSK (ws.map (Prod.map g f)) =
      ((robinsonSchenstedKnuth ws).1.map (map f), (robinsonSchenstedKnuth ws).2.map (map g)) := by
  induction ws using reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    rw [map_append, map_singleton] at hws
    obtain ⟨hins, hidx⟩ := dualRowInsert_map_robinsonSchenstedKnuth_fst hf hws
    simp [ih (pairwise_append.mp hws).1, hins, hidx, appendToRow_map]

end Relabelling

/-- **Dual RSK as RSK**: every list of pairs `ws` is obtained from a list `vs`, whose bottom letters
are pairs `(v, i)` that strictly decrease along `vs` as long as `v` is the same, by forgetting `i`.
The insertion tableau of `ws` under dual RSK is obtained in the same way from that of `vs` under
RSK, and the recording tableaux are equal. -/
private theorem exists_dualRSK_eq_map_robinsonSchenstedKnuth (ws : List (α × β)) :
    ∃ vs : List (α × (β ×ₗ ℕᵒᵈ)), vs.map (Prod.map id (Prod.fst ∘ ofLex)) = ws ∧
      ((vs.map Prod.snd).Pairwise fun p q =>
        (Prod.fst ∘ ofLex) p = (Prod.fst ∘ ofLex) q → q < p) ∧
      dualRSK ws = ((robinsonSchenstedKnuth vs).1.map (map (Prod.fst ∘ ofLex)),
        (robinsonSchenstedKnuth vs).2) := by
  -- Number the pairs in decreasing order.
  obtain ⟨vs, rfl, hvs⟩ : ∃ vs : List (α × (β ×ₗ ℕᵒᵈ)),
      vs.map (Prod.map id (Prod.fst ∘ ofLex)) = ws ∧
        (vs.map Prod.snd).Pairwise fun p q => (ofLex q).2 < (ofLex p).2 :=
    ⟨ws.zipIdx.map fun p => (p.1.1, toLex (p.1.2, OrderDual.toDual p.2)),
      by simp [Function.comp_def], by simp +contextual [pairwise_iff_getElem]⟩
  have hfib := hvs.imp fun {p q} h (he : (Prod.fst ∘ ofLex) p = (Prod.fst ∘ ofLex) q) =>
    Prod.Lex.lt_iff.mpr (.inr ⟨he.symm, h⟩)
  refine ⟨vs, rfl, hfib, ?_⟩
  simpa using dualRSK_map_eq_map_robinsonSchenstedKnuth id Prod.Lex.monotone_fst_ofLex hfib

/-- The two tableaux of dual RSK have the same number of rows. -/
theorem length_dualRSK_snd (ws : List (α × β)) :
    (dualRSK ws).2.length = (dualRSK ws).1.length := by
  obtain ⟨vs, -, -, h⟩ := exists_dualRSK_eq_map_robinsonSchenstedKnuth ws
  simp [h, length_robinsonSchenstedKnuth_snd]

/-- **The two tableaux of dual RSK have the same shape**: row `i` of the insertion tableau has as
many cells as row `i` of the recording tableau. -/
theorem length_getD_dualRSK_fst (ws : List (α × β)) (i : ℕ) :
    ((dualRSK ws).1.getD i []).length = ((dualRSK ws).2.getD i []).length := by
  obtain ⟨vs, -, -, h⟩ := exists_dualRSK_eq_map_robinsonSchenstedKnuth ws
  rw [h, ← length_getD_robinsonSchenstedKnuth_fst, ← map_nil (f := Prod.fst ∘ ofLex),
    getD_map, length_map]

/-- No row of the recording tableau of dual RSK is empty. -/
@[simp]
theorem nil_notMem_dualRSK_snd (ws : List (α × β)) : [] ∉ (dualRSK ws).2 := fun hnil => by
  -- The rows of the recording tableau are as long as those of the insertion tableau.
  obtain ⟨i, hi, hrow⟩ := getElem_of_mem hnil
  have hlen := length_getD_dualRSK_fst ws i
  rw [getD_eq_getElem _ _ hi, hrow, getD_eq_getElem _ _ (length_dualRSK_snd ws ▸ hi),
    length_nil, length_eq_zero_iff] at hlen
  exact (isDualTableauRows_dualRSK_fst ws).nil_notMem (hlen ▸ getElem_mem _)

/-- **The insertion tableau of dual RSK has the bottom letters as entries.** -/
theorem flatten_dualRSK_fst_perm (ws : List (α × β)) :
    (dualRSK ws).1.flatten.Perm (ws.map Prod.snd) := by
  obtain ⟨vs, rfl, -, h⟩ := exists_dualRSK_eq_map_robinsonSchenstedKnuth ws
  simpa [h, map_flatten, Prod.map_snd'] using
    (flatten_robinsonSchenstedKnuth_fst_perm vs).map (Prod.fst ∘ ofLex)

/-- **The recording tableau of dual RSK has the top letters as entries.** -/
theorem flatten_dualRSK_snd_perm (ws : List (α × β)) :
    (dualRSK ws).2.flatten.Perm (ws.map Prod.fst) := by
  obtain ⟨vs, rfl, -, h⟩ := exists_dualRSK_eq_map_robinsonSchenstedKnuth ws
  rw [h, map_map]
  exact flatten_robinsonSchenstedKnuth_snd_perm vs

/-- **Dual RSK is RSK for distinct bottom letters.** -/
theorem Nodup.dualRSK_eq_robinsonSchenstedKnuth {ws : List (α × β)} (h : (ws.map Prod.snd).Nodup) :
    dualRSK ws = robinsonSchenstedKnuth ws := by
  simpa using dualRSK_map_eq_map_robinsonSchenstedKnuth (fun a : α => a) (f := fun b : β => b)
    monotone_id (h.imp fun hne he => (hne he).elim)

/-- **Dual RSK commutes with relabelling** the top letters by any map `g` and the bottom letters by
a monotone map `f`, as long as the bottom letters of each fibre of `f` occur in weakly decreasing
order. -/
theorem dualRSK_map {γ δ : Type*} [LinearOrder δ] (g : α → γ) {f : β → δ} (hf : Monotone f)
    {ws : List (α × β)} (hws : (ws.map Prod.snd).Pairwise fun a b => f a = f b → b ≤ a) :
    dualRSK (ws.map (Prod.map g f)) =
      ((dualRSK ws).1.map (map f), (dualRSK ws).2.map (map g)) := by
  -- Both sides are relabellings of the two tableaux of one list of pairs under RSK.
  obtain ⟨vs, rfl, hvs, h⟩ := exists_dualRSK_eq_map_robinsonSchenstedKnuth ws
  have hws' : (vs.map Prod.snd).Pairwise fun p q =>
      f (ofLex p).1 = f (ofLex q).1 → (ofLex q).1 ≤ (ofLex p).1 := by
    simpa [pairwise_map] using hws
  have key := dualRSK_map_eq_map_robinsonSchenstedKnuth g (f := f ∘ Prod.fst ∘ ofLex)
    (hf.comp Prod.Lex.monotone_fst_ofLex) ((hvs.and hws').imp fun h he =>
      (h.2 he).lt_or_eq.elim (fun hlt => Prod.Lex.lt_iff.mpr (.inl hlt)) fun he' => h.1 he'.symm)
  simpa [h, Prod.map_comp_map, Function.comp_assoc] using key

/-- **The recording tableau of dual RSK is a tableau**, for a list of pairs that is strictly
increasing in the lexicographic order. If `α` is linearly ordered, such lists are the two-line
arrays of `0`-`1` matrices. -/
theorem SortedLT.isTableauRows_dualRSK_snd [Preorder α] {ws : List (α × β)}
    (h : (ws.map toLex).SortedLT) : (dualRSK ws).2.IsTableauRows := by
  obtain ⟨vs, rfl, hfib, hvs⟩ := exists_dualRSK_eq_map_robinsonSchenstedKnuth ws
  rw [hvs]
  exact isTableauRows_robinsonSchenstedKnuth_snd <|
    (Prod.Lex.monotone_fst_ofLex.sortedLT_map_toLex_map_iff hfib).mp h

/-! ### Inverting the last step -/

/-- **The row of the last new cell** can be read off the recording tableau: for a list of pairs
ending in `(a, b)` that strictly increases in the lexicographic order, such as the two-line array of
a `0`-`1` matrix, it is the highest row of the recording tableau that ends in the last top letter
`a`. -/
theorem SortedLT.getLast?_getD_dualRSK_snd [Preorder α] {ws : List (α × β)} {a : α} {b : β}
    (h : ((ws ++ [(a, b)]).map toLex).SortedLT) :
    ((dualRSK (ws ++ [(a, b)])).2.getD (dualRowInsertIndex b (dualRSK ws).1) []).getLast? =
        some a ∧
      ∀ i < dualRowInsertIndex b (dualRSK ws).1,
        ((dualRSK (ws ++ [(a, b)])).2.getD i []).getLast? ≠ some a := by
  obtain ⟨us, hus, hfib, heq⟩ := exists_dualRSK_eq_map_robinsonSchenstedKnuth (ws ++ [(a, b)])
  obtain ⟨vs, vs', rfl, rfl, hvs'⟩ := map_eq_append_iff.mp hus
  obtain ⟨⟨a, c⟩, rfl, hc⟩ := map_eq_singleton_iff.mp hvs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  have hfst : Monotone (Prod.fst ∘ ofLex : β ×ₗ ℕᵒᵈ → β) := Prod.Lex.monotone_fst_ofLex
  rw [← hus, hfst.sortedLT_map_toLex_map_iff hfib] at h
  rw [map_append, map_singleton] at hfib
  rw [heq, dualRSK_map_eq_map_robinsonSchenstedKnuth id hfst (pairwise_append.mp hfib).1,
    (dualRowInsert_map_robinsonSchenstedKnuth_fst hfst hfib).2]
  exact getLast?_getD_robinsonSchenstedKnuth_snd vs a c h

/-- **Reverse dual row insertion undoes the last step of dual RSK**: from the row of the last new
cell it recovers the insertion tableau of the earlier pairs and the last bottom letter. -/
@[simp↓]
theorem reverseDualRowInsert_dualRSK_append_singleton_fst (ws : List (α × β)) (w : α × β) :
    reverseDualRowInsert (dualRowInsertIndex w.2 (dualRSK ws).1) (dualRSK (ws ++ [w])).1 =
      ((dualRSK ws).1, some w.2) := by
  have h := isDualTableauRows_dualRSK_fst ws
  rw [dualRSK_append_singleton]
  exact reverseDualRowInsert_dualRowInsert w.2 h.nil_notMem h.sortedLT

/-- Removing the last entry of the row of the last new cell from the recording tableau of dual RSK
gives the recording tableau of the earlier pairs. -/
@[simp↓]
theorem dropLastOfRow_dualRSK_append_singleton_snd (ws : List (α × β)) (w : α × β) :
    dropLastOfRow (dualRowInsertIndex w.2 (dualRSK ws).1) (dualRSK (ws ++ [w])).2 =
      (dualRSK ws).2 := by
  rw [dualRSK_append_singleton]
  exact dropLastOfRow_appendToRow w.1 (nil_notMem_dualRSK_snd ws)
    (length_dualRSK_snd ws ▸ dualRowInsertIndex_le_length _ _)

/-! ### The bijection -/

/-- The rows `L` with every entry `v` of row `i` replaced by the pair `(v, i)`. -/
private def numberRows (L : List (List β)) : List (List (β ×ₗ ℕ)) :=
  L.mapIdx fun i row => row.map fun v => toLex (v, i)

omit [LinearOrder β] in
private theorem map_numberRows (L : List (List β)) :
    (numberRows L).map (map (Prod.fst ∘ ofLex)) = L :=
  ext_getElem (by simp [numberRows]) fun i _ _ => by simp [numberRows, Function.comp_def]

private theorem IsDualTableauRows.numberRows {β : Type*} [PartialOrder β]
    {L : List (List β)} (h : L.IsDualTableauRows) :
    (numberRows L).IsTableauRows where
  nil_notMem := by
    simpa [List.numberRows, mem_iff_getElem] using h.nil_notMem
  sortedLE row hrow := by
    obtain ⟨i, hi, rfl⟩ := mem_mapIdx.mp hrow
    exact (pairwise_map.mpr <| (h.sortedLT _ (getElem_mem hi)).pairwise.imp fun hab =>
      Prod.Lex.toLex_le_toLex.mpr (.inl hab)).sortedLE
  isChain := isChain_iff_getElem.mpr fun i hi => by
    have hi' : i + 1 < L.length := by simpa [List.numberRows] using hi
    have hrow := isChain_iff_getElem.mp h.isChain i hi'
    refine ⟨by simpa [List.numberRows] using hrow.length_le, fun j hu hl => ?_⟩
    simp only [List.numberRows, getElem_mapIdx, getElem_map]
    exact Prod.Lex.toLex_lt_toLex.mpr <|
      (hrow.getElem_rel j (by simpa [List.numberRows] using hu)
        (by simpa [List.numberRows] using hl)).lt_or_eq.imp_right fun he => ⟨he, i.lt_succ_self⟩

private theorem pairwise_rowsKnuthReadingWord_numberRows {β : Type*} [Preorder β]
    {L : List (List β)} (h : ∀ row ∈ L, row.SortedLT) :
    (numberRows L).rowsKnuthReadingWord.Pairwise fun a b =>
      (Prod.fst ∘ ofLex) a = (Prod.fst ∘ ofLex) b → b < a := by
  refine pairwise_rowsKnuthReadingWord.mpr ⟨fun row hrow => ?_, pairwise_iff_getElem.mpr ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_mapIdx.mp hrow
    exact pairwise_map.mpr <| (h _ (getElem_mem hi)).pairwise.imp fun hab he => absurd he hab.ne
  · intro i j hi hj hij a ha b hb he
    simp only [numberRows, getElem_mapIdx, mem_map] at ha hb
    obtain ⟨v, -, rfl⟩ := ha
    obtain ⟨v', -, rfl⟩ := hb
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨he.symm, hij⟩)

/-- If the letters of each fibre of a monotone map `f` to a partial order strictly decrease along
the reading word of `T`, then numbering the entries of the relabelled rows `T.map (map f)` by their
rows is itself a monotone relabelling of `T`. -/
private theorem exists_monotone_map_eq_numberRows {β γ : Type*} [PartialOrder β] [Preorder γ]
    {f : γ → β} (hf : Monotone f) {T : List (List γ)}
    (hT : T.rowsKnuthReadingWord.Pairwise fun a b => f a = f b → b < a) :
    ∃ g : γ → β ×ₗ ℕ, Monotone g ∧ (Prod.fst ∘ ofLex) ∘ g = f ∧
      T.map (map g) = numberRows (T.map (map f)) := by
  classical
  -- The letter `x` is numbered by the first row with an entry of its fibre that is at least `x`.
  refine ⟨fun x => toLex (f x, T.findIdx fun row => ∃ y ∈ row, f y = f x ∧ x ≤ y),
    monotone_toLex_mk_iff.mpr ⟨hf, fun _ _ hx he => findIdx_le_findIdx fun row _ => ?_⟩, rfl,
    ext_getElem (by simp [numberRows]) ?_⟩
  · simpa using fun y hy hyx hxy => ⟨y, hy, hyx.trans he.symm, hx.trans hxy⟩
  intro i hi _
  have hi : i < T.length := by simpa using hi
  simp only [numberRows, getElem_map, getElem_mapIdx, map_map]
  refine map_congr_left fun x hx => congrArg (fun n => toLex (f x, n)) ((findIdx_eq hi).mpr
    ⟨by simpa using ⟨x, hx, rfl, le_rfl⟩, fun j hj => ?_⟩)
  -- The entries of the fibre in higher rows are smaller.
  simpa using fun y hy (he : f y = f x) => (pairwise_iff_getElem.mp
    (pairwise_rowsKnuthReadingWord.mp hT).2 j i (hj.trans hi) hi hj x hx y hy he.symm).not_ge

/-- **Every list of pairs has the tableaux of RSK, up to numbering**: a list of pairs `ws` is
obtained by forgetting the second components `i` of the bottom letters `(v, i)` of a list whose
insertion tableau under RSK is that of `ws` under dual RSK with entries numbered by their rows, and
whose recording tableau is that of `ws` under dual RSK. -/
private theorem exists_robinsonSchenstedKnuth_eq_numberRows (ws : List (α × β)) :
    ∃ vs : List (α × (β ×ₗ ℕ)), vs.map (Prod.map id (Prod.fst ∘ ofLex)) = ws ∧
      robinsonSchenstedKnuth vs = (numberRows (dualRSK ws).1, (dualRSK ws).2) := by
  obtain ⟨vs, rfl, hvs, h⟩ := exists_dualRSK_eq_map_robinsonSchenstedKnuth ws
  have hfst : Monotone (Prod.fst ∘ ofLex : β ×ₗ ℕᵒᵈ → β) := Prod.Lex.monotone_fst_ofLex
  obtain ⟨g, hg, hgf, hT⟩ := exists_monotone_map_eq_numberRows hfst
    ((pairwise_rowsKnuthReadingWord_robinsonSchenstedKnuth_fst hfst).mpr hvs)
  refine ⟨vs.map (Prod.map id g), by simp [Prod.map_comp_map, hgf], ?_⟩
  -- The numbered letters are distinct, so the condition on the fibres of `g` is empty.
  have hnodup : ((vs.map Prod.snd).map g).Nodup := by
    refine (((flatten_robinsonSchenstedKnuth_fst_perm vs).map g).nodup_iff).mp ?_
    rw [← ((rowsKnuthReadingWord_perm_flatten _).map g).nodup_iff, ← rowsKnuthReadingWord_map, hT]
    refine (pairwise_rowsKnuthReadingWord_numberRows ?_).imp fun hab he =>
      (hab (congrArg _ he)).ne' he
    simpa [h] using (isDualTableauRows_dualRSK_fst
      (vs.map (Prod.map id (Prod.fst ∘ ofLex)))).sortedLT
  rw [robinsonSchenstedKnuth_map id hg ((pairwise_map.mp hnodup).imp fun hne he => absurd he hne),
    hT, h]
  simp

/-- **Inverting dual RSK by RSK**: let every row of `L` be strictly increasing. If the insertion
tableau of `vs` under RSK is `L` with entries numbered by their rows, then forgetting the numbers
gives a list of pairs with insertion tableau `L` under dual RSK and the recording tableau of `vs`.
Moreover, the bottom letters `(v, i)` of `vs` strictly decrease along `vs` as long as `v` is the
same. -/
private theorem dualRSK_map_of_robinsonSchenstedKnuth_fst_eq_numberRows
    {vs : List (α × (β ×ₗ ℕ))} {L : List (List β)} (hL : ∀ row ∈ L, row.SortedLT)
    (h : (robinsonSchenstedKnuth vs).1 = numberRows L) :
    ((vs.map Prod.snd).Pairwise fun a b =>
        (Prod.fst ∘ ofLex) a = (Prod.fst ∘ ofLex) b → b < a) ∧
      dualRSK (vs.map (Prod.map id (Prod.fst ∘ ofLex))) = (L, (robinsonSchenstedKnuth vs).2) := by
  have hvs := (pairwise_rowsKnuthReadingWord_robinsonSchenstedKnuth_fst
    Prod.Lex.monotone_fst_ofLex).mp (h ▸ pairwise_rowsKnuthReadingWord_numberRows hL)
  refine ⟨hvs, ?_⟩
  rw [dualRSK_map_eq_map_robinsonSchenstedKnuth id Prod.Lex.monotone_fst_ofLex hvs, h,
    map_numberRows]
  simp

/-- **Dual RSK is injective** on the lists of pairs that strictly increase in the lexicographic
order, such as the two-line arrays of `0`-`1` matrices. -/
theorem dualRSK_injOn [Preorder α] :
    Set.InjOn (dualRSK (α := α) (β := β)) {ws | (ws.map toLex).SortedLT} := by
  intro ws hws ws' hws' h
  -- The two arrays come from arrays with the same tableaux under RSK.
  obtain ⟨vs, rfl, hvs⟩ := exists_robinsonSchenstedKnuth_eq_numberRows ws
  obtain ⟨vs', rfl, hvs'⟩ := exists_robinsonSchenstedKnuth_eq_numberRows ws'
  have hsorted {us : List (α × (β ×ₗ ℕ))}
      (hus : ((us.map (Prod.map id (Prod.fst ∘ ofLex))).map toLex).SortedLT)
      (h : (robinsonSchenstedKnuth us).1 =
        numberRows (dualRSK (us.map (Prod.map id (Prod.fst ∘ ofLex)))).1) :
      (us.map toLex).SortedLE :=
    (Prod.Lex.monotone_fst_ofLex.sortedLT_map_toLex_map_iff
      (dualRSK_map_of_robinsonSchenstedKnuth_fst_eq_numberRows
        (isDualTableauRows_dualRSK_fst _).sortedLT h).1).mp hus
  rw [robinsonSchenstedKnuth_injOn (hsorted hws congr(($hvs).1)) (hsorted hws' congr(($hvs').1))
    (by rw [hvs, hvs', h])]

/-- **Dual RSK is a bijection** from the two-line arrays of `0`-`1` matrices, that is, the lists of
pairs that strictly increase in the lexicographic order, onto the pairs of a dual tableau and a
tableau of the same shape. The dual tableaux are the transposes of the tableaux
(`List.isDualTableauRows_iff_exists_transpose_eq`). -/
theorem bijOn_dualRSK [LinearOrder α] :
    Set.BijOn (dualRSK (α := α) (β := β)) {ws | (ws.map toLex).SortedLT}
      {p | p.1.IsDualTableauRows ∧ p.2.IsTableauRows ∧
        ∀ i, (p.1.getD i []).length = (p.2.getD i []).length} := by
  refine ⟨fun ws h => ⟨isDualTableauRows_dualRSK_fst ws, h.isTableauRows_dualRSK_snd,
    length_getD_dualRSK_fst ws⟩, dualRSK_injOn, fun p ⟨hP, hQ, hlen⟩ => ?_⟩
  obtain ⟨vs, hvs, h⟩ := (exists_robinsonSchenstedKnuth_eq_iff
    (p := (numberRows p.1, p.2))).mpr ⟨hP.numberRows, hQ, fun i => by
      rw [← hlen, ← length_map (f := Prod.fst ∘ ofLex),
        ← getD_map (f := map (Prod.fst ∘ ofLex)), map_numberRows, map_nil]⟩
  obtain ⟨hfib, hdual⟩ := dualRSK_map_of_robinsonSchenstedKnuth_fst_eq_numberRows hP.sortedLT
    congr(($h).1)
  have hfst : Monotone (Prod.fst ∘ ofLex : β ×ₗ ℕ → β) := Prod.Lex.monotone_fst_ofLex
  exact ⟨_, (hfst.sortedLT_map_toLex_map_iff hfib).mpr hvs, by rw [hdual, h]⟩

/-- **Dual RSK**: the bijection from the two-line arrays of `0`-`1` matrices onto the pairs of a
dual tableau and a tableau of the same shape. -/
noncomputable def dualRSKEquiv [LinearOrder α] :
    {ws : List (α × β) // (ws.map toLex).SortedLT} ≃
      {p : List (List β) × List (List α) // p.1.IsDualTableauRows ∧ p.2.IsTableauRows ∧
        ∀ i, (p.1.getD i []).length = (p.2.getD i []).length} :=
  bijOn_dualRSK.equiv dualRSK

/-- `List.dualRSKEquiv` sends a two-line array to its insertion and recording tableaux. -/
@[simp]
theorem dualRSKEquiv_apply_coe [LinearOrder α]
    (ws : {ws : List (α × β) // (ws.map toLex).SortedLT}) :
    (dualRSKEquiv ws : List (List β) × List (List α)) = dualRSK ws.val := (rfl)

end List
