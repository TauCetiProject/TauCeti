/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.Zip
public import TauCeti.Data.Fintype.Fiber.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.GetD
import TauCeti.Algebra.BigOperators.Fin

/-!
# Occurrence and transition counts of a finite word

A word `w : Fin N → α` over an arbitrary alphabet `α` has two elementary statistics: the
**occurrence count** `occCount w a`, the number of positions carrying the letter `a`, and — for a
word of length `n + 1` — the **transition count** `transitionCount w a b`, the number of positions
at which the letter `a` is immediately followed by the letter `b`.

The main result is that a word of positive length is determined up to rearrangement by its first
letter together with its transition counts:

`exists_perm_comp_of_transitionCount_eq`.

The mechanism is a conservation law. Summing `transitionCount w a ·` recovers the number of
positions other than the last carrying `a`, and summing `transitionCount w · a` recovers the number
of positions other than the first carrying `a`; comparing the two expressions for `occCount w a`
pins the last letter once the first letter is known, and then pins every occurrence count. Equal
occurrence counts glue the fibrewise bijections into a permutation of the positions.

This is the combinatorial heart of Markov exchangeability (Diaconis–Freedman), where the
transition counts of a path are the sufficient statistic: see
`TauCeti/Probability/Exchangeability/MarkovExchangeable.lean`.

## Main definitions

* `TauCeti.transitionCount`: the number of positions of a word at which a given ordered pair of
  letters occurs consecutively.

## Main results

* `TauCeti.occCount_eq_of_transitionCount_eq`: equal first letters and equal transition counts
  force equal occurrence counts.
* `TauCeti.exists_perm_comp_of_transitionCount_eq`: two such words are rearrangements of each
  other.
* `TauCeti.consecutivePairs_append_cons`: splitting a word at a letter splits its consecutive
  pairs.
* `TauCeti.transitionCount_getD`: the transition counts of a list, read as a `Fin`-indexed word,
  count its consecutive pairs.
* `List.count_eq_card_filter_range`, `List.count_consecutivePairs_eq_card_filter_range`: the
  occurrences of a letter in a list, and of a pair among its consecutive pairs, counted by position.
* `TauCeti.prod_consecutivePairs_getD`: a product of transition weights along a list, read as a
  `Fin`-indexed word, is the product over its consecutive pairs.
* `TauCeti.prod_transitionCount`: a product of transition weights along a word depends on the word
  only through its transition counts.
* `TauCeti.prod_eq_of_transitionCount_eq`: the resulting comparison of two words with equal
  transition counts.

## References

* P. Diaconis and D. Freedman, "de Finetti's theorem for Markov chains", *Annals of Probability*
  8 (1980), 115–130.
-/

public section

noncomputable section

open Finset

open Function (occCount occCount_eq_card_filter occCount_castSucc occCount_succ)

namespace TauCeti

variable {α : Type*}

/-- The number of positions `i` of the word `w` at which the letter `a` is immediately followed by
the letter `b`. -/
def transitionCount {n : ℕ} (w : Fin (n + 1) → α) (a b : α) : ℕ :=
  occCount (fun i : Fin n => (w i.castSucc, w i.succ)) (a, b)

/-- Transition counts are occurrence counts of consecutive pairs. -/
theorem transitionCount_def {n : ℕ} (w : Fin (n + 1) → α) (a b : α) :
    transitionCount w a b = occCount (fun i : Fin n => (w i.castSucc, w i.succ)) (a, b) := (rfl)

/-- The transition count as the cardinality of a `Finset` of positions. -/
theorem transitionCount_eq_card_filter [DecidableEq α] {n : ℕ} (w : Fin (n + 1) → α) (a b : α) :
    transitionCount w a b = #{i : Fin n | w i.castSucc = a ∧ w i.succ = b} := by
  simp only [transitionCount_def, occCount_eq_card_filter, Prod.mk.injEq]

/-- Splitting off the last transition: the transitions in a word are those in its initial segment
together with a possible transition at the final position. -/
theorem transitionCount_comp_castSucc_add_last [DecidableEq α] {n : ℕ}
    (w : Fin (n + 2) → α) (a b : α) :
    transitionCount (w ∘ Fin.castSucc) a b +
        (if w (Fin.castSucc (Fin.last n)) = a ∧ w (Fin.last (n + 1)) = b then 1 else 0) =
      transitionCount w a b := by
  simpa only [transitionCount_def, Function.comp_def, Prod.mk.injEq, Fin.succ_castSucc,
    Fin.succ_last] using
    occCount_castSucc (fun i : Fin (n + 1) => (w i.castSucc, w i.succ)) (a, b)

/-- Splitting off the first transition: the transitions in a word are those in its final segment
together with a possible transition at the first position. -/
theorem transitionCount_comp_succ_add_zero [DecidableEq α] {n : ℕ}
    (w : Fin (n + 2) → α) (a b : α) :
    transitionCount (w ∘ Fin.succ) a b + (if w 0 = a ∧ w 1 = b then 1 else 0) =
      transitionCount w a b := by
  simpa only [transitionCount_def, Function.comp_def, Prod.mk.injEq, Fin.succ_castSucc,
    Fin.castSucc_zero, Fin.succ_zero_eq_one] using
    occCount_succ (fun i : Fin (n + 1) => (w i.castSucc, w i.succ)) (a, b)

/-! ## Words presented as lists

A word can equally be presented as a list, read through `List.getD`; its transitions are then the
occurrences among the list `List.consecutivePairs` of consecutive pairs supplied by Mathlib.
-/

/-- Splitting a word at a letter `y` splits its consecutive pairs: those of the part up to and
including `y`, followed by those of the part from `y` on. -/
theorem consecutivePairs_append_cons (l : List α) (y : α) (m : List α) :
    (l ++ y :: m).consecutivePairs = (l ++ [y]).consecutivePairs ++ (y :: m).consecutivePairs := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons z l =>
      have key : ((z :: l) ++ y :: m).consecutivePairs =
          ((z :: l) ++ [y]).consecutivePairs ++ (y :: m).consecutivePairs := ih
      simp only [List.cons_append, List.consecutivePairs_cons_cons] at key ⊢
      rw [key]

/-- **Transition counts count consecutive pairs.** Reading a list of length `n + 1` as a word
indexed by `Fin (n + 1)`, its transition count from `a` to `b` is the number of occurrences of
`(a, b)` among its consecutive pairs. -/
theorem transitionCount_getD [DecidableEq α] (d a b : α) :
    ∀ (n : ℕ) (l : List α), l.length = n + 1 →
      transitionCount (fun i : Fin (n + 1) => l.getD i.val d) a b =
        l.consecutivePairs.count (a, b)
  | _, [], hl => by simp at hl
  | n, [x], hl => by
    obtain rfl : n = 0 := by simp only [List.length_cons, List.length_nil] at hl; omega
    rw [transitionCount_eq_card_filter]
    simp [List.consecutivePairs]
  | n, x :: y :: t, hl => by
    obtain rfl : n = t.length + 1 := by simp only [List.length_cons] at hl; omega
    have hstep := transitionCount_comp_succ_add_zero
      (w := fun i : Fin (t.length + 2) => (x :: y :: t).getD i.val d) a b
    have htail : ((fun i : Fin (t.length + 2) => (x :: y :: t).getD i.val d) ∘ Fin.succ) =
        fun i : Fin (t.length + 1) => (y :: t).getD i.val d := by
      funext i
      simp only [Function.comp_apply, Fin.val_succ, List.getD_cons_succ]
    rw [htail] at hstep
    rw [← hstep, transitionCount_getD d a b t.length (y :: t) rfl,
      List.consecutivePairs_cons_cons, List.count_cons]
    simp only [Fin.val_zero, Fin.val_one, List.getD_cons_zero, List.getD_cons_succ, beq_iff_eq,
      Prod.mk.injEq]

/-- The number of occurrences of `a` in a list is the number of positions with entry `a`. -/
theorem _root_.List.count_eq_card_filter_range [DecidableEq α] (l : List α) (a : α) :
    l.count a = #{k ∈ range l.length | l[k]? = some a} := by
  rw [← Fin.card_filter_univ_eq_card_filter_range]
  conv_lhs => rw [← List.ofFn_getElem (xs := l), List.count_ofFn]
  simp

/-- The number of occurrences of `(a, b)` among the consecutive pairs of a list is the number of
positions `k` with entry `a` for which the entry at `k + 1` is `b`. -/
theorem _root_.List.count_consecutivePairs_eq_card_filter_range [DecidableEq α] (l : List α)
    (a b : α) :
    l.consecutivePairs.count (a, b) =
      #{k ∈ range l.length | l[k]? = some a ∧ l[k + 1]? = some b} := by
  rw [List.count_eq_card_filter_range]
  congr 1 with k
  simp only [mem_filter, mem_range, List.getElem?_zip_eq_some, List.getElem?_tail]
  refine and_congr_left fun h => ?_
  have := (List.getElem?_eq_some_iff.mp h.1).1
  have := (List.getElem?_eq_some_iff.mp h.2).1
  simp only [List.length_zip, List.length_tail]
  omega

/-- **A product of transition weights along a word is a product over its consecutive pairs.**
Reading a list of length `n + 1` as a word indexed by `Fin (n + 1)`, the product of a weight over
the `n` transitions of the word is the product of that weight over the list of its consecutive
pairs. This is the multiplicative counterpart of `transitionCount_getD`. -/
theorem prod_consecutivePairs_getD {M : Type*} [CommMonoid M] (p : α → α → M) (d : α) :
    ∀ (n : ℕ) (l : List α), l.length = n + 1 →
      ∏ i : Fin n, p (l.getD i.val d) (l.getD (i.val + 1) d) =
        (l.consecutivePairs.map fun q => p q.1 q.2).prod
  | _, [], hl => by simp at hl
  | n, [x], hl => by
    obtain rfl : n = 0 := by simp only [List.length_cons, List.length_nil] at hl; omega
    simp [List.consecutivePairs]
  | n, x :: y :: t, hl => by
    obtain rfl : n = t.length + 1 := by simp only [List.length_cons] at hl; omega
    rw [Fin.prod_univ_succ, List.consecutivePairs_cons_cons]
    have htail : ∀ i : Fin t.length,
        p ((x :: y :: t).getD i.succ.val d) ((x :: y :: t).getD (i.succ.val + 1) d) =
          p ((y :: t).getD i.val d) ((y :: t).getD (i.val + 1) d) := fun i => by simp
    rw [Finset.prod_congr rfl fun i _ => htail i,
      prod_consecutivePairs_getD p d t.length (y :: t) rfl]
    simp

/-- Summing the transitions out of `a` counts the positions carrying `a` other than the last one.
The index set `S` only has to contain the successors of transitions in `w`. -/
theorem sum_transitionCount_right {n : ℕ} (w : Fin (n + 1) → α) {S : Finset α}
    (hS : ∀ i : Fin n, w i.succ ∈ S) (a : α) :
    ∑ b ∈ S, transitionCount w a b = occCount (w ∘ Fin.castSucc) a := by
  classical
  rw [occCount_eq_card_filter,
    card_eq_sum_card_fiberwise (f := fun i : Fin n => w i.succ) (t := S)
      fun i _ => hS i]
  refine sum_congr rfl fun b _ => ?_
  rw [transitionCount_eq_card_filter, filter_filter]
  rfl

/-- Summing the transitions into `a` counts the positions carrying `a` other than the first one.
The index set `S` only has to contain the predecessors of transitions in `w`. -/
theorem sum_transitionCount_left {n : ℕ} (w : Fin (n + 1) → α) {S : Finset α}
    (hS : ∀ i : Fin n, w i.castSucc ∈ S) (b : α) :
    ∑ a ∈ S, transitionCount w a b = occCount (w ∘ Fin.succ) b := by
  classical
  rw [occCount_eq_card_filter,
    card_eq_sum_card_fiberwise (f := fun i : Fin n => w i.castSucc) (t := S)
      fun i _ => hS i]
  refine sum_congr rfl fun a _ => ?_
  rw [transitionCount_eq_card_filter, filter_filter]
  exact congrArg _ (filter_congr fun i _ => by simp [and_comm])

/-- Implementation helper: two words over a common alphabet take all their values in one common
`Finset`, namely the union of their images. This supplies the index set that
`sum_transitionCount_left`, `sum_transitionCount_right`, and `prod_transitionCount` ask for when
two words are compared. -/
private theorem exists_finset_forall_mem {N : ℕ} (u v : Fin N → α) :
    ∃ S : Finset α, (∀ i, u i ∈ S) ∧ ∀ i, v i ∈ S := by
  classical
  exact ⟨image u univ ∪ image v univ,
    fun i => mem_union_left _ (mem_image_of_mem u (mem_univ i)),
    fun i => mem_union_right _ (mem_image_of_mem v (mem_univ i))⟩

/-- **The transition counts and the first letter determine the occurrence counts.** -/
theorem occCount_eq_of_transitionCount_eq {n : ℕ} {u v : Fin (n + 1) → α} (h0 : u 0 = v 0)
    (h : ∀ a b, transitionCount u a b = transitionCount v a b) (a : α) :
    occCount u a = occCount v a := by
  classical
  obtain ⟨S, hSu, hSv⟩ := exists_finset_forall_mem u v
  have hin : occCount (u ∘ Fin.succ) a = occCount (v ∘ Fin.succ) a := by
    rw [← sum_transitionCount_left u (fun i => hSu i.castSucc) a,
      ← sum_transitionCount_left v (fun i => hSv i.castSucc) a]
    exact sum_congr rfl fun c _ => h c a
  have hu_zero := occCount_succ u a
  have hv_last := occCount_castSucc v a
  have hv_zero := occCount_succ v a
  rw [h0] at hu_zero
  omega

/-- **Words with the same first letter and the same transition counts are rearrangements of each
other.** This is the elementary fact underlying Markov exchangeability: the transition counts of a
path, together with its starting point, are a sufficient statistic finer than the occurrence
counts, so any symmetry expressed through them is implied by exchangeability. -/
theorem exists_perm_comp_of_transitionCount_eq {n : ℕ} {u v : Fin (n + 1) → α} (h0 : u 0 = v 0)
    (h : ∀ a b, transitionCount u a b = transitionCount v a b) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), v ∘ σ = u :=
  Function.exists_perm_of_occCount_eq (occCount_eq_of_transitionCount_eq h0 h)

/-- **A product of transition weights along a word is a function of its transition counts.** The
index set `S` only has to contain both endpoints of every transition in `w`. -/
theorem prod_transitionCount {M : Type*} [CommMonoid M] {n : ℕ} (w : Fin (n + 1) → α)
    {S : Finset α} (hS : ∀ i : Fin n, w i.castSucc ∈ S ∧ w i.succ ∈ S)
    (p : α → α → M) :
    ∏ i : Fin n, p (w i.castSucc) (w i.succ) =
      ∏ ab ∈ S ×ˢ S, p ab.1 ab.2 ^ transitionCount w ab.1 ab.2 := by
  classical
  simpa only [transitionCount_def] using
    (Function.prod_occCount_pow (fun i : Fin n => (w i.castSucc, w i.succ))
      (T := S ×ˢ S) (fun i => mem_product.mpr (hS i)) (fun ab => p ab.1 ab.2)).symm

/-- **Words with the same transition counts have the same product of transition weights.** This is
`prod_transitionCount` with the index set eliminated: the two words are compared through the common
`Finset` of letters they use. -/
theorem prod_eq_of_transitionCount_eq {M : Type*} [CommMonoid M] {n : ℕ} {u v : Fin (n + 1) → α}
    (h : ∀ a b, transitionCount u a b = transitionCount v a b) (p : α → α → M) :
    ∏ i : Fin n, p (u i.castSucc) (u i.succ) = ∏ i : Fin n, p (v i.castSucc) (v i.succ) := by
  obtain ⟨S, hSu, hSv⟩ := exists_finset_forall_mem u v
  rw [prod_transitionCount u (fun i : Fin n => ⟨hSu i.castSucc, hSu i.succ⟩) p,
    prod_transitionCount v (fun i : Fin n => ⟨hSv i.castSucc, hSv i.succ⟩) p]
  exact prod_congr rfl fun ab _ => by rw [h ab.1 ab.2]

end TauCeti

end

end
