/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Data.Finset.Inversions
public import TauCeti.Data.List.BlockRotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import TauCeti.Data.List.Count

/-!
# Inversions, descents and the major index of words given as lists

A list `l` over an ordered type is read as the word `l.get : Fin l.length → α`. Its
inversions are `Finset.univ.inversions l.get`, and its major index is
`TauCeti.maj (TauCeti.descentSet l.get)`. This file records how the number of inversions changes
when a letter is added at either end of the list, and how the major index changes when one is
appended, which is what an induction on the list needs. It also records how the number of inversions
changes when the blocks of the list are rotated (`List.rotateBlocks`), and how the
number of descents changes when a letter is prepended or two words are joined.

## Main results

* `List.card_univ_inversions_get_ofFn`, `List.descentSet_get_ofFn`: the word of the list
  `[u 0, …, u (n - 1)]` has as many inversions as the word `u : Fin n → α`, and the same descents.
* `List.card_univ_inversions_get_cons`: prepending `a` adds one inversion for each letter smaller
  than `a`.
* `List.card_univ_inversions_get_append_singleton`: appending `a` adds one inversion for each letter
  greater than `a`.
* `List.card_univ_inversions_get_rotateBlocks`: if the last letter satisfies `p`, and interchanging
  adjacent letters `x` and `z` with `p x` false and `p z` true always changes the number of
  inversions by `c`, then rotating the blocks changes it by `c` for each letter not satisfying `p`.
* `List.length_mem_descentSet_get_append_cons_cons`: the position of a letter `a` followed by `b` is
  a descent exactly when `b < a`.
* `List.maj_descentSet_get_append_singleton`: appending `a` adds the length of the list to the major
  index if the last letter is greater than `a`, and nothing otherwise.
* `List.card_descentSet_get_cons`, `List.card_descentSet_get_append_cons`: the number of descents of
  `a :: l`, and of a word cut in two before a letter `b`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §§1.3–1.4.
* The statements on `l ++ [a]` and on the inversions of `a :: l`, and the proof for the inversions
  of `l ++ [a]`, follow `numInversions_get_cons`, `numInversions_append_singleton` and
  `maj_append_singleton` in `EnumerativeCombinatorics/Permutation/MajorIndex.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. The inversions of `rotateBlocks p l` generalise
  `numInversions_foataShift_gt` and `numInversions_foataShift_lt` of the same file.
-/

public section

open Finset TauCeti

namespace List

section Inversions

variable {α : Type*} [LinearOrder α]

/-- The word of the list of the letters of `u` has as many inversions as `u`. -/
@[simp]
theorem card_univ_inversions_get_ofFn {n : ℕ} (u : Fin n → α) :
    #(univ.inversions (ofFn u).get) = #(univ.inversions u) :=
  congrArg (fun w : Σ n, Fin n → α ↦ #(univ.inversions w.2)) (equivSigmaTuple.right_inv ⟨n, u⟩)

/-- Prepending a letter `a` to a word adds one inversion for each letter smaller than `a`. -/
theorem card_univ_inversions_get_cons (a : α) (l : List α) :
    #(univ.inversions (a :: l).get) = #(univ.inversions l.get) + l.countP (· < a) := by
  have hcount : l.countP (· < a) = #{j : Fin l.length | l.get j < a} := by
    conv_lhs => rw [← ofFn_get l, countP_ofFn]
    simp only [decide_eq_true_eq]
  have htail : (a :: l).get ∘ (0 : Fin (l.length + 1)).succAbove = l.get := by
    ext j
    simp
  have h := card_univ_inversions_eq_comp_succAbove (a :: l).get (0 : Fin (l.length + 1))
  rw [htail, Fin.card_filter_univ_succ] at h
  simpa [hcount] using h

/-- Appending a letter `a` to a word adds one inversion for each letter greater than `a`. -/
theorem card_univ_inversions_get_append_singleton (l : List α) (a : α) :
    #(univ.inversions (l ++ [a]).get) = #(univ.inversions l.get) + l.countP (a < ·) := by
  induction l with
  | nil => rw [nil_append, card_univ_inversions_get_cons, countP_nil, countP_nil]
  | cons x l ih =>
    rw [cons_append, card_univ_inversions_get_cons, card_univ_inversions_get_cons, ih,
      countP_append, countP_singleton, countP_cons]
    simp only [decide_eq_true_eq]
    omega

/-- If the last letter of `l`, if any, satisfies `p`, then rotating the blocks of `l` cut after the
letters satisfying `p` changes the number of inversions by `c` for each letter not satisfying `p`,
provided that interchanging adjacent letters `x` and `z`, with `x` before `z`, `p x` false and `p z`
true, always changes that number by `c`. -/
theorem card_univ_inversions_get_rotateBlocks {p : α → Bool} {c : ℤ}
    (hc : ∀ x z, p x = false → p z = true →
      (if x < z then 1 else 0) - (if z < x then 1 else 0) = c)
    {l : List α} (hl : ∀ z ∈ l.getLast?, p z = true) :
    (#(univ.inversions (rotateBlocks p l).get) : ℤ) =
      #(univ.inversions l.get) + c * l.countP (!p ·) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih := ih (fun _ hz ↦ hl _ (mem_getLast?_cons hz))
    have hperm := (rotateBlocks_perm p l).countP_eq (· < x)
    cases hx : p x with
    | true =>
      rw [rotateBlocks_cons_of_pos hx, card_univ_inversions_get_cons,
        card_univ_inversions_get_cons, hperm]
      simp only [hx, Bool.not_true, countP_cons, Bool.false_eq_true, ite_false, add_zero]
      push_cast
      omega
    | false =>
      obtain ⟨z, t, hz, ht, ht'⟩ := exists_rotateBlocks_cons_of_neg hx
        (by simpa [countP_cons, hx] using countP_pos_of_forall_mem_getLast? hl (cons_ne_nil x l))
      rw [ht] at ih hperm
      have := hc x z hx hz
      rw [ht']
      simp only [card_univ_inversions_get_cons, countP_cons, hx, decide_eq_true_eq, Bool.not_false,
        ite_true] at ih hperm ⊢
      push_cast [← hperm] at ih ⊢
      grind

end Inversions

/-- The word of the list of the letters of `u` has the same descents as `u`. -/
@[simp]
theorem descentSet_get_ofFn {α : Type*} [LT α] [DecidableLT α] {n : ℕ} (u : Fin n → α) :
    descentSet (ofFn u).get = descentSet u := by
  ext i
  simp

/-- If the letters `a` and `b` follow the word `l₁`, then the position of `a` is a descent exactly
when `b < a`. -/
theorem length_mem_descentSet_get_append_cons_cons {α : Type*} [LT α] [DecidableLT α]
    (l₁ : List α) (a b : α) (l₂ : List α) :
    l₁.length ∈ descentSet (l₁ ++ a :: b :: l₂).get ↔ b < a := by
  simp [getElem_append_right]

/-- Appending a letter `a` to a word adds the length of the word to its major index if the last
letter of the word is greater than `a`, and nothing otherwise. -/
theorem maj_descentSet_get_append_singleton {α : Type*} [LT α] [DecidableLT α] (l : List α)
    (a : α) :
    maj (descentSet (l ++ [a]).get) =
      maj (descentSet l.get) + if a < l.getLastD a then l.length else 0 := by
  rcases l.eq_nil_or_concat' with rfl | ⟨l, b, rfl⟩
  · simp [descentSet_eq_empty_of_le_one]
  have hmem : l.length ∉ descentSet (l ++ [b]).get := fun h ↦ by
    simpa using lt_of_mem_descentSet h
  have hdesc : descentSet (l ++ [b] ++ [a]).get =
      if a < b then insert l.length (descentSet (l ++ [b]).get)
      else descentSet (l ++ [b]).get := by
    ext i
    split_ifs <;> simp only [mem_insert, mem_descentSet, get_eq_getElem] <;> grind
  rw [hdesc, getLastD_concat, maj_def, maj_def]
  split_ifs
  · simp [Finset.sum_insert hmem, add_comm]
  · rw [add_zero]

section Descents

variable {α : Type*} [Preorder α] [DecidableLT α]

/-- Prepending a letter `a` to a word adds one descent if the first letter of the word is smaller
than `a`, and none otherwise. -/
theorem card_descentSet_get_cons (a : α) (l : List α) :
    #(descentSet (a :: l).get) = #(descentSet l.get) + if l.headD a < a then 1 else 0 := by
  cases l with
  | nil => simp [descentSet_eq_empty_of_le_one]
  | cons b l =>
    have h : descentSet (a :: b :: l).get =
        if b < a then insert 0 ((descentSet (b :: l).get).map (addRightEmbedding 1))
        else (descentSet (b :: l).get).map (addRightEmbedding 1) := by
      ext i
      cases i <;> split_ifs <;> simp [*]
    rw [h, headD_cons]
    split_ifs <;> simp

/-- The descents of a word cut into `l₁` and `b :: l₂` are those of the two parts, and one more at
the cut if the last letter of `l₁` is greater than `b`. -/
theorem card_descentSet_get_append_cons (l₁ : List α) (b : α) (l₂ : List α) :
    #(descentSet (l₁ ++ b :: l₂).get) = #(descentSet l₁.get) + #(descentSet (b :: l₂).get) +
      if b < l₁.getLastD b then 1 else 0 := by
  induction l₁ with
  | nil => simp [descentSet_eq_empty_of_le_one]
  | cons a l ih =>
    cases l with
    | nil => simp [card_descentSet_get_cons a, descentSet_eq_empty_of_le_one]
    | cons c l =>
      have hhead : (c :: l ++ b :: l₂).headD a = (c :: l).headD a := by simp
      have hlast : (a :: c :: l).getLastD b = (c :: l).getLastD b := by simp
      rw [cons_append, card_descentSet_get_cons, ih, card_descentSet_get_cons a (c :: l), hhead,
        hlast]
      omega

end Descents

end List
