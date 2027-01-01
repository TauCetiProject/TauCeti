/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.Combinatorics.Young.RobinsonSchensted
public import TauCeti.Combinatorics.Young.Schensted.Bumping
public import TauCeti.Data.List.Sort
import Mathlib.Data.List.Pairwise

/-!
# The Robinson--Schensted--Knuth correspondence for two-line arrays

A **two-line array** is a list of pairs `(u₁, v₁), (u₂, v₂), …, (uₙ, vₙ)` which is weakly
increasing in the lexicographic order: for each `k`, either `uₖ < uₖ₊₁`, or `uₖ = uₖ₊₁` and
`vₖ ≤ vₖ₊₁`. When the top letters `uₖ` and the bottom letters `vₖ` are taken from linear orders,
this says that `u₁ ≤ u₂ ≤ ⋯ ≤ uₙ`, and that `vₖ ≤ vₖ₊₁` whenever `uₖ = uₖ₊₁`. Such arrays are then
the same thing as finitely supported matrices of natural numbers, the entry in position `(u, v)`
being the number of occurrences of the pair `(u, v)`.

Knuth's generalization of the Robinson--Schensted correspondence inserts the bottom letters `v₁, v₂,
…, vₙ` one after another into the empty tableau by Schensted row insertion, giving the **insertion
tableau** `P`, and records the top letter `uₖ` at the end of the row in which the insertion of `vₖ`
adds its new cell, giving the **recording tableau** `Q`. Both are semistandard tableaux of the same
shape, `P` has the bottom letters as entries and `Q` the top letters, and, for linear orders, every
such pair arises from exactly one two-line array. The proof that `Q` is semistandard and that the
array can be recovered rests on the bumping lemma (`TauCeti.rowInsert_column_lt_of_le`): the letters
inserted under equal top letters weakly increase, so they add their cells in strictly increasing
columns, and the cells recorded with a given top letter form a horizontal strip. The last of them is
therefore the rightmost occurrence of the largest entry of `Q`, which sits at the end of the highest
row ending in that entry; reverse row insertion from that cell (`TauCeti.reverseRowInsert`) undoes
the last step.

The bottom letters are always taken from a linear order, which row insertion needs. For the top
letters a preorder is enough to show that `Q` is semistandard and that the correspondence is
injective on two-line arrays. In a two-line array over a preorder, two consecutive top letters
satisfy `uₖ < uₖ₊₁` or `uₖ = uₖ₊₁`, so they are never distinct letters with `uₖ ≤ uₖ₊₁ ≤ uₖ`. The
description of the image, and with it the bijection `TauCeti.robinsonSchenstedKnuthEquiv`, is
proved for top letters from a linear order.

## Main definitions

* `TauCeti.robinsonSchenstedKnuth`: the insertion and recording tableaux of a list of pairs.
* `TauCeti.robinsonSchenstedKnuthEquiv`: the Robinson--Schensted--Knuth correspondence, as a
  bijection from two-line arrays onto pairs of semistandard tableaux of the same shape, for top
  letters from a linear order.

## Main statements

* `TauCeti.length_getD_robinsonSchenstedKnuth_fst`: the two tableaux have the same shape.
* `TauCeti.flatten_robinsonSchenstedKnuth_fst_perm` and
  `TauCeti.flatten_robinsonSchenstedKnuth_snd_perm`: the entries of the insertion and recording
  tableaux are the bottom and the top letters of the array.
* `TauCeti.isTableauRows_robinsonSchenstedKnuth_snd`: the recording tableau of a two-line array is
  semistandard, for top letters from a preorder.
* `TauCeti.notMem_getD_robinsonSchenstedKnuth_snd_of_lt`: no row of the recording tableau above the
  last cell contains the last top letter.
* `TauCeti.robinsonSchenstedKnuth_injOn`: the correspondence is injective on two-line arrays, for
  top letters from a preorder.
* `TauCeti.exists_robinsonSchenstedKnuth_eq_iff`: for top letters from a linear order, the image of
  the two-line arrays consists of the pairs of semistandard tableaux of the same shape.
* `TauCeti.robinsonSchenstedKnuth_map`: the correspondence commutes with relabelling the top
  letters, and the bottom letters by a monotone map, provided that bottom letters with the same
  image occur in weakly increasing order. This reduces two-line arrays to arrays of distinct
  letters.
* `TauCeti.findIdx?_robinsonSchenstedKnuth_snd`: if the `k`-th top letter occurs only once among
  the top letters, the row of the recording tableau containing it is the `k`-th letter of the
  recording word.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 4.1.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Section 7.11.
-/

public section

namespace TauCeti

open List

variable {α β : Type*}

/-! ### The correspondence -/

section Correspondence

variable [LinearOrder β]

/-- The **Robinson--Schensted--Knuth correspondence** of a list of pairs
`(u₁, v₁), …, (uₙ, vₙ)`: the rows of the insertion tableau `(⋯((∅ ← v₁) ← v₂) ⋯) ← vₙ`, together
with the rows of the recording tableau, obtained by appending `uₖ` at the end of the row in which
the insertion of `vₖ` adds its new cell. -/
def robinsonSchenstedKnuth (ws : List (α × β)) : List (List β) × List (List α) :=
  ws.foldl (fun p w => (rowInsert w.2 p.1, appendToRow w.1 (rowInsertIndex w.2 p.1) p.2)) ([], [])

/-- The empty list of pairs has two empty tableaux. -/
@[simp]
theorem robinsonSchenstedKnuth_nil :
    robinsonSchenstedKnuth ([] : List (α × β)) = ([], []) := (rfl)

/-- Appending a pair `w` inserts `w.2` into the insertion tableau, and appends `w.1` to the row
of the recording tableau in which the new cell lies. -/
@[simp]
theorem robinsonSchenstedKnuth_append_singleton (ws : List (α × β)) (w : α × β) :
    robinsonSchenstedKnuth (ws ++ [w]) =
      (rowInsert w.2 (robinsonSchenstedKnuth ws).1,
        appendToRow w.1 (rowInsertIndex w.2 (robinsonSchenstedKnuth ws).1)
          (robinsonSchenstedKnuth ws).2) := by
  simp [robinsonSchenstedKnuth]

/-- The insertion tableau of a list of pairs is the insertion tableau of its bottom word. -/
theorem robinsonSchenstedKnuth_fst (ws : List (α × β)) :
    (robinsonSchenstedKnuth ws).1 = (robinsonSchensted (ws.map Prod.snd)).1 := by
  induction ws using reverseRecOn with
  | nil => simp
  | append_singleton ws w ih => simp [ih]

/-- The recording tableau of a list of pairs is built from the top word and the recording word of
the bottom word: each top letter is appended to the row given by the corresponding letter of the
recording word. -/
theorem _root_.List.robinsonSchenstedKnuth_snd_eq_foldl (ws : List (α × β)) :
    (robinsonSchenstedKnuth ws).2 =
      ((ws.map Prod.fst).zip (robinsonSchensted (ws.map Prod.snd)).2).foldl
        (fun Q p => appendToRow p.1 p.2 Q) [] := by
  induction ws using reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    simp [robinsonSchenstedKnuth_fst, ih, zip_append]

/-- The insertion tableau is a tableau. -/
theorem isTableauRows_robinsonSchenstedKnuth_fst (ws : List (α × β)) :
    (robinsonSchenstedKnuth ws).1.IsTableauRows := by
  rw [robinsonSchenstedKnuth_fst]
  exact isTableauRows_robinsonSchensted_fst _

/-- The two tableaux have the same number of rows. -/
theorem length_robinsonSchenstedKnuth_snd (ws : List (α × β)) :
    (robinsonSchenstedKnuth ws).2.length = (robinsonSchenstedKnuth ws).1.length := by
  induction ws using reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    rw [robinsonSchenstedKnuth_append_singleton, length_rowInsert,
      length_appendToRow _ (ih ▸ rowInsertIndex_le_length _ _), ih]

private theorem rowInsertIndex_le_length_snd (ws : List (α × β)) (b : β) :
    rowInsertIndex b (robinsonSchenstedKnuth ws).1 ≤ (robinsonSchenstedKnuth ws).2.length :=
  length_robinsonSchenstedKnuth_snd ws ▸ rowInsertIndex_le_length _ _

/-- **The two tableaux have the same shape**: row `i` of the insertion tableau has as many cells
as row `i` of the recording tableau. -/
theorem length_getD_robinsonSchenstedKnuth_fst (ws : List (α × β)) (i : ℕ) :
    ((robinsonSchenstedKnuth ws).1.getD i []).length =
      ((robinsonSchenstedKnuth ws).2.getD i []).length := by
  induction ws using reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    rw [robinsonSchenstedKnuth_append_singleton, length_getD_rowInsert,
      length_getD_appendToRow _ (rowInsertIndex_le_length_snd ws w.2), ih]

/-- **The insertion tableau has the bottom letters as entries.** -/
theorem flatten_robinsonSchenstedKnuth_fst_perm (ws : List (α × β)) :
    (robinsonSchenstedKnuth ws).1.flatten.Perm (ws.map Prod.snd) := by
  rw [robinsonSchenstedKnuth_fst]
  exact flatten_robinsonSchensted_fst_perm _

/-- **The recording tableau has the top letters as entries.** -/
theorem flatten_robinsonSchenstedKnuth_snd_perm (ws : List (α × β)) :
    (robinsonSchenstedKnuth ws).2.flatten.Perm (ws.map Prod.fst) := by
  induction ws using reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    rw [robinsonSchenstedKnuth_append_singleton, map_append, map_singleton]
    exact (flatten_appendToRow_perm _ _ _).trans (ih.append_right _)

/-- **The Robinson--Schensted--Knuth correspondence commutes with relabelling** the top letters by
any map `g` and the bottom letters by a monotone map `f`, as long as the bottom letters of each
fibre of `f` occur in weakly increasing order. -/
theorem robinsonSchenstedKnuth_map {γ δ : Type*} [LinearOrder δ] (g : α → γ) {f : β → δ}
    (hf : Monotone f) {ws : List (α × β)}
    (hws : (ws.map Prod.snd).Pairwise fun a b => f a = f b → a ≤ b) :
    robinsonSchenstedKnuth (ws.map (Prod.map g f)) =
      ((robinsonSchenstedKnuth ws).1.map (map f), (robinsonSchenstedKnuth ws).2.map (map g)) := by
  induction ws using reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    rw [map_append, map_singleton] at hws
    have hws' := (pairwise_append.mp hws).1
    -- The relabelled bottom word has the relabelled insertion tableau and the same recording word,
    -- whose last letter is the row of the new cell.
    have hmap := robinsonSchensted_map hf hws
    simp only [map_append, map_singleton, robinsonSchensted_append_singleton,
      robinsonSchensted_map hf hws', ← robinsonSchenstedKnuth_fst, Prod.mk.injEq,
      append_singleton_inj] at hmap
    obtain ⟨hins, -, hidx⟩ := hmap
    rw [map_append, map_singleton, robinsonSchenstedKnuth_append_singleton,
      robinsonSchenstedKnuth_append_singleton, ih hws']
    simp only [Prod.map_fst, Prod.map_snd, hins, hidx, appendToRow_map]

/-- **The row of a top letter in the recording tableau**: if the `k`-th top letter of a list of
pairs occurs only once among the top letters, then it lies in the row of the recording tableau given
by the `k`-th letter of the recording word of the bottom word. -/
theorem findIdx?_robinsonSchenstedKnuth_snd [DecidableEq α] {ws : List (α × β)} {k : ℕ}
    (hk : k < ws.length) (hcount : (ws.map Prod.fst).count ws[k].1 = 1) :
    (robinsonSchenstedKnuth ws).2.findIdx? (fun row => ws[k].1 ∈ row) =
      (robinsonSchensted (ws.map Prod.snd)).2[k]? := by
  induction ws using reverseRecOn with
  | nil => simp at hk
  | append_singleton ws w ih =>
    rw [map_append, map_singleton, count_append] at hcount
    have hle := rowInsertIndex_le_length_snd ws w.2
    rw [robinsonSchenstedKnuth_append_singleton, map_append, map_singleton,
      robinsonSchensted_append_singleton]
    rcases Nat.lt_or_ge k ws.length with hk' | hk'
    · rw [getElem_append_left hk'] at hcount ⊢
      have hpos : 0 < (ws.map Prod.fst).count ws[k].1 :=
        count_pos_iff.mpr (mem_map_of_mem (getElem_mem hk'))
      have hzero : count ws[k].1 [w.1] = 0 := by omega
      have hne : ws[k].1 ≠ w.1 := fun h => count_eq_zero.mp hzero (mem_singleton.mpr h)
      rw [findIdx?_mem_appendToRow_of_ne hne, ih hk' (by omega),
        getElem?_append_left (by simpa using hk')]
    · obtain rfl : k = ws.length := le_antisymm (Nat.le_of_lt_succ (by simpa using hk)) hk'
      simp only [getElem_concat_length rfl] at hcount ⊢
      rw [count_singleton_self, Nat.add_eq_right, count_eq_zero] at hcount
      have hw : w.1 ∉ (robinsonSchenstedKnuth ws).2.flatten := fun hw =>
        hcount ((flatten_robinsonSchenstedKnuth_snd_perm ws).subset hw)
      rw [findIdx?_mem_appendToRow_self (fun row hrow hw' => hw (mem_flatten_of_mem hrow hw')) hle,
        ← length_map (f := Prod.snd), ← length_robinsonSchensted_snd, getElem?_concat_length,
        robinsonSchenstedKnuth_fst]

/-- The entries of the recording tableau of the earlier pairs of a two-line array are smaller than
or equal to the last top letter. For a preorder this says more than
`TauCeti.le_of_mem_flatten_robinsonSchenstedKnuth_snd`. -/
theorem lt_or_eq_of_mem_flatten_robinsonSchenstedKnuth_snd [Preorder α] {ws : List (α × β)}
    {w : α × β} (h : ((ws ++ [w]).map toLex).SortedLE) {x : α}
    (hx : x ∈ (robinsonSchenstedKnuth ws).2.flatten) : x < w.1 ∨ x = w.1 := by
  obtain ⟨v, hv, rfl⟩ := mem_map.mp ((flatten_robinsonSchenstedKnuth_snd_perm ws).subset hx)
  rw [map_append, map_singleton, sortedLE_iff_pairwise, pairwise_append] at h
  have hvw := h.2.2 _ (mem_map_of_mem hv) _ (mem_singleton_self _)
  exact (Prod.Lex.toLex_le_toLex.mp hvw).imp_right And.left

/-- The entries of the recording tableau of the earlier pairs of a two-line array are at most the
last top letter. -/
theorem le_of_mem_flatten_robinsonSchenstedKnuth_snd [Preorder α] {ws : List (α × β)} {w : α × β}
    (h : ((ws ++ [w]).map toLex).SortedLE) {x : α}
    (hx : x ∈ (robinsonSchenstedKnuth ws).2.flatten) : x ≤ w.1 :=
  (lt_or_eq_of_mem_flatten_robinsonSchenstedKnuth_snd h hx).elim le_of_lt le_of_eq

/-- The entries of the recording tableau of a two-line array are smaller than or equal to the last
top letter. -/
private theorem lt_or_eq_of_mem_flatten_snd_append [Preorder α] {ws : List (α × β)} {w : α × β}
    (h : ((ws ++ [w]).map toLex).SortedLE) {x : α}
    (hx : x ∈ (robinsonSchenstedKnuth (ws ++ [w])).2.flatten) : x < w.1 ∨ x = w.1 := by
  rw [robinsonSchenstedKnuth_append_singleton] at hx
  rcases mem_append.mp ((flatten_appendToRow_perm _ _ _).subset hx) with hx | hx
  · exact lt_or_eq_of_mem_flatten_robinsonSchenstedKnuth_snd h hx
  · exact .inr (mem_singleton.mp hx)

section Preorder

variable [Preorder α]

/-- **The cells recorded with the last top letter form a horizontal strip**: in the recording
tableau of the earlier pairs of a two-line array ending in `(a, b)`, every cell containing `a` lies
strictly to the left of the cell added by inserting `b`. -/
private theorem lt_of_getElem?_getD_snd_eq_some (ws : List (α × β)) (a : α) (b : β)
    (h : ((ws ++ [(a, b)]).map toLex).SortedLE) {i j : ℕ}
    (ha : ((robinsonSchenstedKnuth ws).2.getD i [])[j]? = some a) :
    j < ((robinsonSchenstedKnuth ws).1.getD (rowInsertIndex b (robinsonSchenstedKnuth ws).1)
      []).length := by
  induction ws using reverseRecOn generalizing a b i j with
  | nil => simp at ha
  | append_singleton ws w ih =>
    obtain ⟨hws, hlast⟩ := sortedLE_append_singleton.mp (by rwa [map_append] at h)
    have hwab := hlast (toLex w) (by simp)
    have hP := isTableauRows_robinsonSchenstedKnuth_fst ws
    -- If `w` also has top letter `a`, its bottom letter is at most `b`, so by the bumping lemma
    -- the cell added for `w` lies strictly left of the cell added for `b`.
    have hcol (hw : w.1 = a) :
        ((robinsonSchenstedKnuth ws).1.getD (rowInsertIndex w.2 (robinsonSchenstedKnuth ws).1)
          []).length <
        ((rowInsert w.2 (robinsonSchenstedKnuth ws).1).getD
          (rowInsertIndex b (rowInsert w.2 (robinsonSchenstedKnuth ws).1)) []).length := by
      refine rowInsert_column_lt_of_le hP ?_
      rcases Prod.Lex.toLex_le_toLex.mp hwab with hlt | ⟨-, hle⟩
      · exact absurd hw (ne_of_lt hlt)
      · exact hle
    -- An old cell containing `a` forces `w.1 = a`, and then lies left of the cell added for `w`.
    have hold (ha' : ((robinsonSchenstedKnuth ws).2.getD i [])[j]? = some a) := by
      have haw : a ≤ w.1 := le_of_mem_flatten_robinsonSchenstedKnuth_snd hws
        (mem_flatten_of_mem_getD (mem_of_getElem? ha'))
      have hw : w.1 = a := (Prod.Lex.toLex_le_toLex.mp hwab).elim
        (fun hlt => absurd haw hlt.not_ge) And.left
      exact (ih w.1 w.2 hws (hw ▸ ha')).trans (hcol hw)
    rw [robinsonSchenstedKnuth_append_singleton] at ha ⊢
    rw [getD_appendToRow _ (rowInsertIndex_le_length_snd ws w.2)] at ha
    split_ifs at ha with hi
    · subst hi
      by_cases hj : j < ((robinsonSchenstedKnuth ws).2.getD
          (rowInsertIndex w.2 (robinsonSchenstedKnuth ws).1) []).length
      · rw [getElem?_append_left hj] at ha
        exact hold ha
      · rw [getElem?_append_right (not_lt.mp hj), getElem?_singleton] at ha
        split_ifs at ha with h0
        obtain rfl : w.1 = a := by simpa using ha
        obtain rfl : j = ((robinsonSchenstedKnuth ws).2.getD
            (rowInsertIndex w.2 (robinsonSchenstedKnuth ws).1) []).length := by omega
        rw [← length_getD_robinsonSchenstedKnuth_fst]
        exact hcol rfl
    · exact hold ha

/-- **The recording tableau of a two-line array is a tableau.** -/
theorem isTableauRows_robinsonSchenstedKnuth_snd {ws : List (α × β)}
    (h : (ws.map toLex).SortedLE) : (robinsonSchenstedKnuth ws).2.IsTableauRows := by
  induction ws using reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    have hws := h.of_map_append_left
    have hP := isTableauRows_robinsonSchenstedKnuth_fst ws
    rw [robinsonSchenstedKnuth_append_singleton]
    have hle {i : ℕ} {x : α} (hx : x ∈ (robinsonSchenstedKnuth ws).2.getD i []) : x ≤ w.1 :=
      le_of_mem_flatten_robinsonSchenstedKnuth_snd h (mem_flatten_of_mem_getD hx)
    refine (ih hws).appendToRow (fun x hx => hle hx) fun i hi => ?_
    have hlen := length_getD_succ_lt_of_rowInsertIndex_eq_succ hP hi
    rw [← hi, length_getD_robinsonSchenstedKnuth_fst, length_getD_robinsonSchenstedKnuth_fst]
      at hlen
    refine ⟨hlen, (lt_or_eq_of_mem_flatten_robinsonSchenstedKnuth_snd h
      (mem_flatten_of_mem_getD (getElem_mem _))).resolve_right fun heq => ?_⟩
    -- The entry above the new cell is not the new top letter, by the horizontal strip property.
    have := lt_of_getElem?_getD_snd_eq_some ws w.1 w.2 h
      (List.getElem?_eq_some_iff.mpr ⟨hlen, heq⟩)
    rw [length_getD_robinsonSchenstedKnuth_fst, hi] at this
    exact lt_irrefl _ (hi ▸ this)

/-- The last top letter of a two-line array is the entry recorded at the end of the row of the
last new cell, and no higher row of the recording tableau ends in it. -/
private theorem getLast?_getD_robinsonSchenstedKnuth_snd (ws : List (α × β)) (a : α) (b : β)
    (h : ((ws ++ [(a, b)]).map toLex).SortedLE) :
    ((robinsonSchenstedKnuth (ws ++ [(a, b)])).2.getD
        (rowInsertIndex b (robinsonSchenstedKnuth ws).1) []).getLast? = some a ∧
      ∀ i < rowInsertIndex b (robinsonSchenstedKnuth ws).1,
        ((robinsonSchenstedKnuth (ws ++ [(a, b)])).2.getD i []).getLast? ≠ some a := by
  have hk := rowInsertIndex_le_length_snd ws b
  simp only [robinsonSchenstedKnuth_append_singleton, getD_appendToRow _ hk, ite_true]
  refine ⟨by simp, fun i hi hlast => ?_⟩
  simp only [hi.ne, ite_false] at hlast
  obtain ⟨ys, hys⟩ := getLast?_eq_some_iff.mp hlast
  -- That row ends in `a` at column `ys.length`, which is left of the new cell, yet the row is at
  -- least as long as the row above the new cell, which is longer than the new cell's column.
  have hcol := lt_of_getElem?_getD_snd_eq_some ws a b h (i := i) (j := ys.length)
    (by rw [hys]; simp)
  have hP := isTableauRows_robinsonSchenstedKnuth_fst ws
  obtain ⟨m, hm⟩ : ∃ m, rowInsertIndex b (robinsonSchenstedKnuth ws).1 = m + 1 :=
    Nat.exists_eq_add_of_lt (Nat.zero_le _ |>.trans_lt hi) |>.imp fun _ h => by omega
  have hlen := length_getD_succ_lt_of_rowInsertIndex_eq_succ hP hm
  have hanti' : Antitone fun n => ((robinsonSchenstedKnuth ws).1.getD n []).length :=
    antitone_nat_of_succ_le hP.length_getD_succ_le
  have hanti := hanti' (show i ≤ m by omega)
  dsimp only at hanti
  rw [length_getD_robinsonSchenstedKnuth_fst ws i] at hanti
  rw [hys] at hanti
  simp only [length_append, length_singleton] at hanti
  rw [← hm] at hlen
  omega

/-- **The last cell is the highest one of its horizontal strip**: in the recording tableau of the
earlier pairs of a two-line array ending in `(a, b)`, no row above the row of the cell added by
inserting `b` contains `a`. -/
theorem notMem_getD_robinsonSchenstedKnuth_snd_of_lt {ws : List (α × β)} {a : α} {b : β}
    (h : ((ws ++ [(a, b)]).map toLex).SortedLE) {i : ℕ}
    (hi : i < rowInsertIndex b (robinsonSchenstedKnuth ws).1) :
    a ∉ (robinsonSchenstedKnuth ws).2.getD i [] := by
  intro ha
  -- The largest entry `a` of the weakly increasing row `i` would be its last entry.
  refine (getLast?_getD_robinsonSchenstedKnuth_snd ws a b h).2 i hi ?_
  have hne := ne_nil_of_mem ha
  have hsorted : ((robinsonSchenstedKnuth ws).2.getD i []).SortedLE :=
    (isTableauRows_robinsonSchenstedKnuth_snd h.of_map_append_left).sortedLE_getD i
  rw [robinsonSchenstedKnuth_append_singleton,
    getD_appendToRow _ (rowInsertIndex_le_length_snd ws b), ite_eq_right hi.ne,
    getLast?_eq_some_getLast hne]
  exact congrArg some <| (lt_or_eq_of_mem_flatten_robinsonSchenstedKnuth_snd h
    (mem_flatten_of_mem_getD (getLast_mem hne))).resolve_left
      (hsorted.pairwise.rel_getLast ha).not_gt

/-- **One step of inverting the correspondence.** If the two-line arrays `ws ++ [w]` and
`vs ++ [v]` have the same insertion and recording tableaux, then `w = v`, and `ws` and `vs` have
the same tableaux. -/
private theorem eq_and_robinsonSchenstedKnuth_eq_of_append_singleton {ws vs : List (α × β)}
    {w v : α × β} (hws : ((ws ++ [w]).map toLex).SortedLE)
    (hvs : ((vs ++ [v]).map toLex).SortedLE)
    (h : robinsonSchenstedKnuth (ws ++ [w]) = robinsonSchenstedKnuth (vs ++ [v])) :
    w = v ∧ robinsonSchenstedKnuth ws = robinsonSchenstedKnuth vs := by
  obtain ⟨a, b⟩ := w
  obtain ⟨a', b'⟩ := v
  obtain ⟨hlastw, hminw⟩ := getLast?_getD_robinsonSchenstedKnuth_snd ws a b hws
  obtain ⟨hlastv, hminv⟩ := getLast?_getD_robinsonSchenstedKnuth_snd vs a' b' hvs
  -- Both last top letters are the largest entry of the common recording tableau.
  have hmem {x : α} {rows : List (List α)} {i : ℕ}
      (hrow : (rows.getD i []).getLast? = some x) : x ∈ rows.flatten :=
    mem_flatten_of_mem_getD (mem_of_getLast? hrow)
  have haa' : a = a' := by
    rcases lt_or_eq_of_mem_flatten_snd_append hvs (h ▸ hmem hlastw) with hlt | heq
    · exact ((lt_or_eq_of_mem_flatten_snd_append hws (h ▸ hmem hlastv)).resolve_left hlt.asymm).symm
    · exact heq
  subst haa'
  -- The rows of the two last new cells agree: each is the highest row ending in `a`.
  have hk : rowInsertIndex b (robinsonSchenstedKnuth ws).1 =
      rowInsertIndex b' (robinsonSchenstedKnuth vs).1 := by
    rcases lt_trichotomy (rowInsertIndex b (robinsonSchenstedKnuth ws).1)
      (rowInsertIndex b' (robinsonSchenstedKnuth vs).1) with hlt | heq | hgt
    · exact absurd (h ▸ hlastw) (hminv _ hlt)
    · exact heq
    · exact absurd (h ▸ hlastv) (hminw _ hgt)
  simp only [robinsonSchenstedKnuth_append_singleton, Prod.mk.injEq] at h
  obtain ⟨hins, hrec⟩ := h
  -- A single row insertion is injective, so the last bottom letters and earlier tableaux agree.
  have := rowInsertEquiv.injective
    (a₁ := (⟨_, isTableauRows_robinsonSchenstedKnuth_fst ws⟩, b))
    (a₂ := (⟨_, isTableauRows_robinsonSchenstedKnuth_fst vs⟩, b'))
    (Subtype.ext (by simp [hins, hk]))
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
  obtain ⟨hP, rfl⟩ := this
  -- Removing the last cell, in the row it was added to, recovers the earlier recording tableaux.
  have hQ : (robinsonSchenstedKnuth ws).2 = (robinsonSchenstedKnuth vs).2 := by
    rw [← dropLastOfRow_appendToRow a
        (isTableauRows_robinsonSchenstedKnuth_snd hws.of_map_append_left).nil_notMem
        (rowInsertIndex_le_length_snd ws b), hrec, ← hk,
      dropLastOfRow_appendToRow a
        (isTableauRows_robinsonSchenstedKnuth_snd hvs.of_map_append_left).nil_notMem
        (hk ▸ rowInsertIndex_le_length_snd vs b)]
  exact ⟨rfl, Prod.ext hP hQ⟩

/-- **The Robinson--Schensted--Knuth correspondence is injective on two-line arrays**: a
two-line array is determined by its insertion and recording tableaux. -/
theorem robinsonSchenstedKnuth_injOn :
    Set.InjOn (robinsonSchenstedKnuth (α := α) (β := β)) {ws | (ws.map toLex).SortedLE} := by
  intro ws hws vs hvs h
  have hlen (us : List (α × β)) : (robinsonSchenstedKnuth us).2.flatten.length = us.length := by
    simpa using (flatten_robinsonSchenstedKnuth_snd_perm us).length_eq
  induction ws using reverseRecOn generalizing vs with
  | nil =>
    have := hlen vs
    rw [← h] at this
    simpa using this.symm
  | append_singleton ws w ih =>
    obtain rfl | ⟨vs, v, rfl⟩ := vs.eq_nil_or_concat'
    · have := hlen (ws ++ [w])
      rw [h] at this
      simp at this
    -- Peel off the last pair and recurse on the earlier two-line arrays.
    obtain ⟨rfl, hrsk⟩ := eq_and_robinsonSchenstedKnuth_eq_of_append_singleton hws hvs h
    rw [ih hws.of_map_append_left hvs.of_map_append_left hrsk]

end Preorder

/-- **Recovering the order of a two-line array**: appending `(a, b)` to a two-line array gives a
two-line array if `a` is at least every top letter so far, and no row of the recording tableau
above the row of the cell added by inserting `b` ends in `a`. -/
private theorem sortedLE_map_toLex_append_singleton_of_forall [PartialOrder α]
    {ws : List (α × β)} (hws : (ws.map toLex).SortedLE) {a : α} {b : β}
    (hmax : ∀ x ∈ (robinsonSchenstedKnuth ws).2.flatten, x ≤ a)
    (hrow : ∀ i < rowInsertIndex b (robinsonSchenstedKnuth ws).1,
      ((robinsonSchenstedKnuth ws).2.getD i []).getLast? ≠ some a) :
    ((ws ++ [(a, b)]).map toLex).SortedLE := by
  rw [map_append, map_singleton, sortedLE_append_singleton, getLast?_map]
  refine ⟨hws, fun _ hv' => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hv'
  obtain ⟨vs, rfl⟩ := getLast?_eq_some_iff.mp hv
  obtain ⟨a', b'⟩ := v
  obtain ⟨hlast, -⟩ := getLast?_getD_robinsonSchenstedKnuth_snd vs a' b' hws
  -- The previous top letter `a'` is an entry of the recording tableau, so it is at most `a`.
  rcases (hmax a' (mem_flatten_of_mem_getD (mem_of_getLast? hlast))).lt_or_eq with hlt | rfl
  · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
  refine Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, ?_⟩)
  -- If `a' = a`, the previous new cell lies weakly below the new one, so `b' ≤ b` by the
  -- bumping lemma.
  refine (rowInsertIndex_le_iff (isTableauRows_robinsonSchenstedKnuth_fst vs).sortedLE b' b).mp ?_
  have hP : (robinsonSchenstedKnuth (vs ++ [(a', b')])).1 =
      rowInsert b' (robinsonSchenstedKnuth vs).1 := by simp
  rw [← hP]
  exact not_lt.mp fun hlt => hrow _ hlt hlast

variable [LinearOrder α]

/-- **The image of the Robinson--Schensted--Knuth correspondence**: a pair of lists of rows is the
pair of insertion and recording tableaux of some two-line array exactly when both are tableaux of
the same shape. -/
theorem exists_robinsonSchenstedKnuth_eq_iff {p : List (List β) × List (List α)} :
    (∃ ws : List (α × β), (ws.map toLex).SortedLE ∧ robinsonSchenstedKnuth ws = p) ↔
      p.1.IsTableauRows ∧ p.2.IsTableauRows ∧
        ∀ i, (p.1.getD i []).length = (p.2.getD i []).length := by
  constructor
  · rintro ⟨ws, hws, rfl⟩
    exact ⟨isTableauRows_robinsonSchenstedKnuth_fst ws,
      isTableauRows_robinsonSchenstedKnuth_snd hws, length_getD_robinsonSchenstedKnuth_fst ws⟩
  obtain ⟨P, Q⟩ := p
  rintro ⟨hP, hQ, hshape⟩
  obtain ⟨n, hn⟩ : ∃ n, Q.flatten.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P Q with
  | _ n ih =>
  dsimp only at hP hQ hshape ⊢
  by_cases hQnil : Q = []
  · subst hQnil
    obtain rfl : P = [] := by
      cases P with
      | nil => rfl
      | cons row rows =>
        have := hshape 0
        simp only [getD_cons_zero, getD_nil, length_nil, length_eq_zero_iff] at this
        exact absurd this (isTableauRows_cons.mp hP).1
    exact ⟨[], by simpa using sortedLE_nil (α := α ×ₗ β), rfl⟩
  -- The largest entry `a` of `Q` ends some row; the highest such row `k` ends in a corner.
  obtain ⟨a, k, hmax, hk, hkmin⟩ := hQ.exists_forall_le_getLast?_getD_eq_some hQnil
  have hcornerQ := hQ.length_getD_succ_lt_of_getLast?_eq_some hmax hk
  have hcornerP : (P.getD (k + 1) []).length < (P.getD k []).length := by rwa [hshape, hshape]
  -- Undo the last step: reverse insertion in `P`, and removal of the last `a` from row `k` of `Q`.
  obtain ⟨b, -, hins, hidx⟩ := rowInsert_reverseRowInsert hP hcornerP
  have hQeq := appendToRow_dropLastOfRow hQ hcornerQ hk
  have hperm := flatten_appendToRow_perm a k (dropLastOfRow k Q)
  rw [hQeq] at hperm
  have hlen' : (dropLastOfRow k Q).flatten.length < n := by
    rw [← hn, hperm.length_eq, length_append, length_singleton]
    omega
  obtain ⟨ws, hws, hrsk⟩ := ih _ hlen' _ _ (hP.reverseRowInsert hcornerP)
    (hQ.dropLastOfRow hcornerQ)
    (length_getD_reverseRowInsert_eq_length_getD_dropLastOfRow hP hshape hcornerQ) rfl
  refine ⟨ws ++ [(a, b)], sortedLE_map_toLex_append_singleton_of_forall hws
    (fun x hx => hmax x (hperm.symm.subset (mem_append_left [a] (by rwa [hrsk] at hx))))
    fun i hi => ?_, ?_⟩
  · -- The rows above row `k` are unchanged, and none of them ends in `a` by the choice of `k`.
    rw [hrsk] at hi ⊢
    rw [hidx] at hi
    simp only [getD_dropLastOfRow (Nat.zero_lt_of_lt hcornerQ)
      (fun _ j hj ↦ hQ.length_getD_eq_zero_of_le (k := k + 1) (by omega) hj) i, hi.ne, ite_false]
    exact hkmin i hi
  · rw [robinsonSchenstedKnuth_append_singleton, hrsk]
    simp only
    rw [hidx, hins, hQeq]

/-- **The Robinson--Schensted--Knuth correspondence**: inserting the bottom letters of a two-line
array into the empty tableau and recording the top letters in the rows of the new cells is a
bijection from two-line arrays onto the pairs of tableaux of the same shape. -/
noncomputable def robinsonSchenstedKnuthEquiv :
    {ws : List (α × β) // (ws.map toLex).SortedLE} ≃
      {p : List (List β) × List (List α) // p.1.IsTableauRows ∧ p.2.IsTableauRows ∧
        ∀ i, (p.1.getD i []).length = (p.2.getD i []).length} :=
  Equiv.ofBijective
    (fun ws => ⟨robinsonSchenstedKnuth ws.val,
      exists_robinsonSchenstedKnuth_eq_iff.mp ⟨ws.val, ws.property, rfl⟩⟩)
    ⟨fun ws vs h => Subtype.ext (robinsonSchenstedKnuth_injOn ws.property vs.property
        (congrArg Subtype.val h)),
      fun p => (exists_robinsonSchenstedKnuth_eq_iff.mpr p.property).elim fun ws hws =>
        ⟨⟨ws, hws.1⟩, Subtype.ext hws.2⟩⟩

/-- `robinsonSchenstedKnuthEquiv` sends a two-line array to its insertion and recording
tableaux. -/
@[simp]
theorem robinsonSchenstedKnuthEquiv_apply_coe
    (ws : {ws : List (α × β) // (ws.map toLex).SortedLE}) :
    (robinsonSchenstedKnuthEquiv ws : List (List β) × List (List α)) =
      robinsonSchenstedKnuth ws.val := (rfl)

end Correspondence

end TauCeti
