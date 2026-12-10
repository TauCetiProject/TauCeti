/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Data.Finset.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Binary words as subsets, and the subwords of a binary word

A binary word `d : ι → ZMod 2` is the indicator of its support, and its Hamming weight is the
cardinality of that support. This file records the correspondence as an equivalence
`TauCeti.binaryWordEquivFinset` with the subsets of `ι`, and uses it to count binary words.

A *subword* of a binary word `c` is a word `d` vanishing wherever `c` does, that is a word whose
support lies in the support of `c`. The subwords of `c` correspond to the subsets of the support
of `c` (`TauCeti.binarySubwordEquiv`), so there are `2 ^ wt c` of them, of which `2 ^ (wt c - 1)`
have even weight, and as many have odd weight when `c ≠ 0`. These counts are what is needed to
count sign patterns with a prescribed parity on the support of a codeword, as in the enumeration
of the short vectors of lattices built from binary codes.

## Main definitions

* `TauCeti.binaryWordEquivFinset`: binary words on `ι` as subsets of `ι`.
* `TauCeti.binarySubwordEquiv`: the subwords of `c` as subsets of the support of `c`.

## Main results

* `TauCeti.natCard_hammingNorm_eq`: there are `(card ι).choose n` binary words of weight `n`.
* `TauCeti.natCard_subtype_apply_ne_zero`, `TauCeti.natCard_subtype_apply_eq_zero`: the support
  of a word over any alphabet with a zero, and its complement, counted as subtypes.
* `TauCeti.natCard_binarySubword`, `TauCeti.natCard_binarySubword_even`,
  `TauCeti.natCard_binarySubword_odd`: the numbers of subwords of `c`, of its subwords of even
  weight and of its subwords of odd weight.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

section Equiv

variable [DecidableEq ι]

/-- A binary word on `ι` is the indicator of its support: the equivalence sends a word to the set
of coordinates where it is nonzero, and a subset to its indicator. -/
def binaryWordEquivFinset : (ι → ZMod 2) ≃ Finset ι where
  toFun d := {k | d k ≠ 0}
  invFun t := fun k ↦ if k ∈ t then 1 else 0
  left_inv d := by
    funext k
    have key : ∀ x : ZMod 2, (if x ≠ 0 then 1 else 0) = x := by decide
    simpa using key (d k)
  right_inv t := by
    ext k
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    by_cases h : k ∈ t <;> simp [h, h10]

/-- A coordinate lies in the support of a binary word exactly when the word is nonzero there. -/
@[simp]
theorem mem_binaryWordEquivFinset {d : ι → ZMod 2} {k : ι} :
    k ∈ binaryWordEquivFinset d ↔ d k ≠ 0 := by
  simp [binaryWordEquivFinset]

/-- The binary word of a subset is its indicator. -/
@[simp]
theorem binaryWordEquivFinset_symm_apply (t : Finset ι) (k : ι) :
    binaryWordEquivFinset.symm t k = if k ∈ t then 1 else 0 :=
  (rfl)

/-- The support of a binary word has as many elements as the Hamming weight of the word. -/
@[simp]
theorem card_binaryWordEquivFinset (d : ι → ZMod 2) :
    #(binaryWordEquivFinset d) = hammingNorm d :=
  (rfl)

/-- The subwords of a binary word `c`, the words vanishing wherever `c` does, correspond to the
subsets of the support of `c`: a subword is sent to its own support. -/
def binarySubwordEquiv (c : ι → ZMod 2) :
    {d : ι → ZMod 2 // ∀ k, c k = 0 → d k = 0} ≃ Finset {k // c k ≠ 0} where
  toFun d := (binaryWordEquivFinset d.val).subtype fun k ↦ c k ≠ 0
  invFun S := ⟨binaryWordEquivFinset.symm (S.map (Function.Embedding.subtype _)), fun k hk ↦ by
    simp [hk]⟩
  left_inv d := by
    refine Subtype.ext (funext fun k ↦ ?_)
    have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    by_cases h : d.val k = 0
    · simp [h]
    · have hc : c k ≠ 0 := fun h0 ↦ h (d.property k h0)
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [hc, key _ h, h10]
  right_inv S := by
    ext ⟨k, hk⟩
    simp [hk]

/-- A coordinate of the support of `c` lies in the subset attached to a subword `d` exactly when
`d` is nonzero there. -/
@[simp]
theorem mem_binarySubwordEquiv {c : ι → ZMod 2} {d : {d : ι → ZMod 2 // ∀ k, c k = 0 → d k = 0}}
    {k : {k // c k ≠ 0}} : k ∈ binarySubwordEquiv c d ↔ d.val k ≠ 0 := by
  simp [binarySubwordEquiv]

/-- The subset attached to a subword has as many elements as the Hamming weight of the
subword. -/
@[simp]
theorem card_binarySubwordEquiv (c : ι → ZMod 2)
    (d : {d : ι → ZMod 2 // ∀ k, c k = 0 → d k = 0}) :
    #(binarySubwordEquiv c d) = hammingNorm d.val := by
  have h : ∀ k ∈ binaryWordEquivFinset d.val, c k ≠ 0 := fun k hk h0 ↦
    mem_binaryWordEquivFinset.mp hk (d.property k h0)
  rw [← card_binaryWordEquivFinset]
  exact (card_subtype _ _).trans (congrArg card (filter_true_of_mem h))

end Equiv

/-- **There are `(card ι).choose n` binary words of weight `n`.** -/
theorem natCard_hammingNorm_eq (n : ℕ) :
    Nat.card {d : ι → ZMod 2 // hammingNorm d = n} = (Fintype.card ι).choose n := by
  classical
  rw [Nat.card_congr (binaryWordEquivFinset.subtypeEquiv (q := fun t : Finset ι ↦ #t = n)
    fun d ↦ by rw [card_binaryWordEquivFinset]), Nat.card_eq_fintype_card, Fintype.card_finset_len]

/-- The support of a word, as a subtype, has as many elements as the Hamming weight of the
word. -/
theorem natCard_subtype_apply_ne_zero {β : ι → Type*} [∀ i, DecidableEq (β i)] [∀ i, Zero (β i)]
    (x : ∀ i, β i) : Nat.card {i // x i ≠ 0} = hammingNorm x := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- The complement of the support of a word, as a subtype, has `card ι - wt x` elements. -/
theorem natCard_subtype_apply_eq_zero {β : ι → Type*} [∀ i, DecidableEq (β i)] [∀ i, Zero (β i)]
    (x : ∀ i, β i) : Nat.card {i // x i = 0} = Fintype.card ι - hammingNorm x := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_filter_eq_zero_add_hammingNorm x,
    Nat.add_sub_cancel]

/-- **A binary word `c` has `2 ^ wt c` subwords.** -/
theorem natCard_binarySubword (c : ι → ZMod 2) :
    Nat.card {d : ι → ZMod 2 // ∀ k, c k = 0 → d k = 0} = 2 ^ hammingNorm c := by
  classical
  rw [Nat.card_congr (binarySubwordEquiv c), Nat.card_eq_fintype_card, Fintype.card_finset,
    ← Nat.card_eq_fintype_card, natCard_subtype_apply_ne_zero]

/-- **A binary word `c` has `2 ^ (wt c - 1)` subwords of even weight.** For `c = 0` this counts
the zero word. -/
theorem natCard_binarySubword_even (c : ι → ZMod 2) :
    Nat.card {d : ι → ZMod 2 // (∀ k, c k = 0 → d k = 0) ∧ Even (hammingNorm d)} =
      2 ^ (hammingNorm c - 1) := by
  classical
  rw [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun d : ι → ZMod 2 ↦
      Even (hammingNorm d)).symm.trans ((binarySubwordEquiv c).subtypeEquiv
      (q := fun S ↦ Even #S) fun d ↦ by rw [card_binarySubwordEquiv])),
    card_even_card_finset, natCard_subtype_apply_ne_zero]

/-- **A nonzero binary word `c` has `2 ^ (wt c - 1)` subwords of odd weight.** -/
theorem natCard_binarySubword_odd {c : ι → ZMod 2} (hc : c ≠ 0) :
    Nat.card {d : ι → ZMod 2 // (∀ k, c k = 0 → d k = 0) ∧ Odd (hammingNorm d)} =
      2 ^ (hammingNorm c - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := Function.ne_iff.mp hc
  have : Nonempty {k // c k ≠ 0} := ⟨⟨k, hk⟩⟩
  classical
  rw [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun d : ι → ZMod 2 ↦
      Odd (hammingNorm d)).symm.trans ((binarySubwordEquiv c).subtypeEquiv
      (q := fun S ↦ Odd #S) fun d ↦ by rw [card_binarySubwordEquiv])),
    card_odd_card_finset, natCard_subtype_apply_ne_zero]

end TauCeti
