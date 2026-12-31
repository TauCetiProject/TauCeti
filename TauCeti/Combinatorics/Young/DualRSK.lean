/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.KnuthCorrespondence
public import TauCeti.Combinatorics.Young.Schensted.Transpose

/-!
# The dual Robinson--Schensted--Knuth correspondence

The dual Robinson--Schensted--Knuth correspondence, **dual RSK**, applies to the `0`-`1` matrices of
finite support. Such a matrix is the same thing as its two-line array: the list of the pairs
`(u₁, v₁), (u₂, v₂), …, (uₙ, vₙ)` of indices of its nonzero entries, strictly increasing in the
lexicographic order. The bottom letters `v₁, v₂, …, vₙ` are inserted one after another into the
empty tableau by dual row insertion (`TauCeti.dualRowInsert`), giving the **insertion tableau** `P`,
and the top letter `uₖ` is recorded at the end of the row in which the insertion of `vₖ` adds its
new cell, giving the **recording tableau** `Q`. The two have the same shape, `P` has the bottom
letters as entries and `Q` the top letters. The transpose of `P` is a semistandard tableau, for any
list of pairs, and `Q` is one for the two-line array of a `0`-`1` matrix. The last statement fails
without strict increase: the recording tableau of `(0, 0), (0, 0)` has the entry `0` twice in one
column.

The properties of the recording tableau are deduced from those of the ordinary correspondence
`TauCeti.robinsonSchenstedKnuth`. Dual row insertion treats equal letters as row insertion treats
letters that strictly decrease in the order of their insertion. So if a list of pairs is obtained by
applying a monotone map to bottom letters, and letters with equal images strictly decrease along the
list, then its tableaux under dual RSK are the images of the tableaux of the original list under RSK
(`List.dualRSK_map_eq_map_robinsonSchenstedKnuth`). Every list of pairs is of this form.

## Main definitions

* `List.dualRSK`: the insertion and recording tableaux of a list of pairs under dual RSK.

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
  `EnumerativeCombinatorics/YoungTableau/DualRSK/Content.lean`. There the recording tableau is
  studied through the columns of successive new cells; here it is deduced from the ordinary
  correspondence.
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

/-- **Dual RSK is RSK before a relabelling** of the top letters by any map `g` and of the bottom
letters by a monotone map `f`, as long as the bottom letters of each fibre of `f` occur in strictly
decreasing order. -/
theorem dualRSK_map_eq_map_robinsonSchenstedKnuth {γ δ : Type*} [LinearOrder γ] (g : α → δ)
    {f : γ → β} (hf : Monotone f) {ws : List (α × γ)}
    (hws : (ws.map Prod.snd).Pairwise fun a b => f a = f b → b < a) :
    dualRSK (ws.map (Prod.map g f)) =
      ((robinsonSchenstedKnuth ws).1.map (map f), (robinsonSchenstedKnuth ws).2.map (map g)) := by
  -- The induction also shows that equal images in lower rows come from larger letters.
  suffices h : dualRSK (ws.map (Prod.map g f)) = ((robinsonSchenstedKnuth ws).1.map (map f),
      (robinsonSchenstedKnuth ws).2.map (map g)) ∧ (robinsonSchenstedKnuth ws).1.Pairwise
        fun upper lower => ∀ a ∈ lower, ∀ b ∈ upper, f a = f b → b < a from h.1
  induction ws using reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    rw [map_append, map_singleton, pairwise_append] at hws
    obtain ⟨heq, hpw⟩ := ih hws.1
    have hw : ∀ row ∈ (robinsonSchenstedKnuth ws).1, ∀ a ∈ row, f a = f w.2 → w.2 < a :=
      fun row hrow a ha => hws.2.2 a ((flatten_robinsonSchenstedKnuth_fst_perm ws).subset
        (mem_flatten_of_mem hrow ha)) w.2 (mem_singleton_self _)
    obtain ⟨hins, hidx⟩ := dualRowInsert_map_eq_map_rowInsert hf hpw hw
    -- Each row has distinct images, since its image is a row of a dual tableau.
    have hrows : ∀ row ∈ (robinsonSchenstedKnuth ws).1,
        row.Pairwise fun a b => f a = f b → b < a := fun row hrow => by
      have hdual := (isDualTableauRows_dualRSK_fst (ws.map (Prod.map g f))).sortedLT
      rw [heq] at hdual
      exact (pairwise_map.mp (hdual _ (mem_map_of_mem hrow)).pairwise).imp
        fun hab he => absurd he hab.ne
    rw [map_append, map_singleton, dualRSK_append_singleton,
      robinsonSchenstedKnuth_append_singleton, heq]
    refine ⟨by simp [hins, hidx, appendToRow_map], ?_⟩
    rw [rowInsert_def]
    exact pairwise_rowInsertBy (r := (· < ·)) (R := fun a b => f a = f b → b < a)
      (fun _ _ _ _ hxy hxz _ => (not_lt.mp hxz).trans_lt hxy) hrows hpw hw

/-- **Dual RSK as RSK**: every list of pairs `ws` is obtained from a list `vs`, whose bottom letters
are pairs `(v, i)` with `i` strictly decreasing along `vs`, by forgetting `i`. The insertion tableau
of `ws` under dual RSK is obtained in the same way from that of `vs` under RSK, and the recording
tableaux are equal. -/
private theorem exists_dualRSK_eq_map_robinsonSchenstedKnuth (ws : List (α × β)) :
    ∃ vs : List (α × (β ×ₗ ℕᵒᵈ)), vs.map (Prod.map id (Prod.fst ∘ ofLex)) = ws ∧
      (vs.map Prod.snd).Pairwise (fun p q => (ofLex q).2 < (ofLex p).2) ∧
      dualRSK ws = ((robinsonSchenstedKnuth vs).1.map (map (Prod.fst ∘ ofLex)),
        (robinsonSchenstedKnuth vs).2) := by
  -- Number the pairs in decreasing order.
  obtain ⟨vs, rfl, hvs⟩ : ∃ vs : List (α × (β ×ₗ ℕᵒᵈ)),
      vs.map (Prod.map id (Prod.fst ∘ ofLex)) = ws ∧
        (vs.map Prod.snd).Pairwise fun p q => (ofLex q).2 < (ofLex p).2 :=
    ⟨ws.zipIdx.map fun p => (p.1.1, toLex (p.1.2, OrderDual.toDual p.2)),
      by simp [Function.comp_def], by simp +contextual [pairwise_iff_getElem]⟩
  refine ⟨vs, rfl, hvs, ?_⟩
  simpa using dualRSK_map_eq_map_robinsonSchenstedKnuth id (f := Prod.fst ∘ ofLex)
    Prod.Lex.monotone_fst_ofLex (hvs.imp fun h he => Prod.Lex.lt_iff.mpr (.inr ⟨he.symm, h⟩))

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
    (hf.comp Prod.Lex.monotone_fst_ofLex) ((hvs.and hws').imp fun h he => Prod.Lex.lt_iff.mpr
      ((h.2 he).lt_or_eq.imp_right fun he' => ⟨he', h.1⟩))
  simpa [h, Prod.map_comp_map, Function.comp_assoc] using key

/-- **The recording tableau of dual RSK is a tableau**, for a list of pairs that is strictly
increasing in the lexicographic order. Such lists are the two-line arrays of `0`-`1` matrices. -/
theorem SortedLT.isTableauRows_dualRSK_snd [LinearOrder α] {ws : List (α × β)}
    (h : (ws.map toLex).SortedLT) : (dualRSK ws).2.IsTableauRows := by
  obtain ⟨vs, rfl, -, hvs⟩ := exists_dualRSK_eq_map_robinsonSchenstedKnuth ws
  rw [hvs]
  refine isTableauRows_robinsonSchenstedKnuth_snd ?_
  rw [sortedLT_iff_pairwise] at h
  rw [sortedLE_iff_pairwise]
  simp only [map_map, pairwise_map] at h ⊢
  refine h.imp fun hlt => ?_
  -- Bottom letters under equal top letters strictly increase, whatever the second components are.
  exact Prod.Lex.toLex_le_toLex.mpr ((Prod.Lex.toLex_lt_toLex.mp hlt).imp_right fun h =>
    ⟨h.1, (Prod.Lex.lt_iff.mpr (.inl h.2)).le⟩)

end List
