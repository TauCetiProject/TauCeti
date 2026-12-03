/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.Card

/-!
# Signed root-count weights `2ρ_r` on a finite index set

Given a finite index set `n`, an ordering map `l : n → α`, and a decidable relation
`r : n → n → Prop`, the signed root-count weight
`TauCeti.twoRhoOn l r a = #{b | r a b ∧ l b < l a} - #{b | r a b ∧ l a < l b}` counts the net
number of `r`-related indices below versus above `a`. For a symmetric relation `r` and an ordering
`l` injective on `r`-related pairs, this is the sum of the selected positive roots (used both in
lowest `K`-type parameter combinatorics and in `gl_n` Casimir eigenvalues).

## Main definitions and results

* `TauCeti.twoRhoOn`: the signed root-count weight
  `#{b | r a b ∧ l b < l a} - #{b | r a b ∧ l a < l b}`.
* `TauCeti.twoRhoOn_def`: unfolding lemma for `twoRhoOn`.
* `TauCeti.twoRhoOn_neg`: negating `l` negates `twoRhoOn l r`.
* `TauCeti.abs_twoRhoOn_le`: `|twoRhoOn l r a| ≤ Fintype.card n`.
* `TauCeti.twoRhoOn_top_eq_add`: splitting `twoRhoOn` for the universal relation into same-block
  (`ε a = ε b`) and cross-block (`ε a ≠ ε b`) parts.

## Provenance

Adapted from `New.twoRho`, `New.twoRho_neg`, `New.abs_twoRho_le`, and the compact/noncompact split
inside `New.two_mul_lowestKType` in `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to an
arbitrary decidable relation `r` and ordering map `l : n → α`.
-/

public section

namespace TauCeti

variable {n : Type*} [Fintype n]

/-- The signed root-count weight `2ρ_r(a) = #{b | r a b ∧ l b < l a} - #{b | r a b ∧ l a < l b}`
associated to a relation `r` and an ordering map `l : n → α`. For a symmetric relation `r` and an
ordering `l` injective on `r`-related pairs, this is the sum of the selected positive roots. -/
def twoRhoOn {α : Type*} [LT α] [DecidableLT α] (l : n → α) (r : n → n → Prop)
    [DecidableRel r] (a : n) : ℤ :=
  ((Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card : ℤ) -
    (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card

/-- Unfolding lemma for `twoRhoOn`. -/
theorem twoRhoOn_def {α : Type*} [LT α] [DecidableLT α] (l : n → α) (r : n → n → Prop)
    [DecidableRel r] (a : n) :
    twoRhoOn l r a =
      ((Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card : ℤ) -
        (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card :=
  (rfl)

/-- Negating an ordered-group-valued ordering map `l` negates `twoRhoOn l r`. -/
@[simp]
theorem twoRhoOn_neg {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (l : n → α) (r : n → n → Prop) [DecidableRel r] (a : n) :
    twoRhoOn (-l) r a = -twoRhoOn l r a := by
  simp [twoRhoOn_def, Pi.neg_apply]

/-- Each entry of `twoRhoOn l r` has absolute value at most `Fintype.card n`. -/
theorem abs_twoRhoOn_le {α : Type*} [LT α] [DecidableLT α] (l : n → α) (r : n → n → Prop)
    [DecidableRel r] (a : n) :
    |twoRhoOn l r a| ≤ Fintype.card n := by
  have h1 : (Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card ≤ Fintype.card n :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h2 : (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card ≤ Fintype.card n :=
    (Finset.card_filter_le _ _).trans (by simp)
  rw [twoRhoOn_def, abs_le]
  constructor <;> omega

/-- Splitting `twoRhoOn` for the universal relation into compact (`ε a = ε b`) and noncompact
(`ε a ≠ ε b`) parts. -/
theorem twoRhoOn_top_eq_add {α β : Type*} [LT α] [DecidableLT α] [DecidableEq β]
    (l : n → α) (ε : n → β) (a : n) :
    twoRhoOn l (fun _ _ ↦ True) a =
      twoRhoOn l (fun a b ↦ ε a = ε b) a + twoRhoOn l (fun a b ↦ ε a ≠ ε b) a := by
  have hcard : ∀ p : n → Prop, [DecidablePred p] →
      (Finset.univ.filter p).card =
        (Finset.univ.filter fun b ↦ ε a = ε b ∧ p b).card +
          (Finset.univ.filter fun b ↦ ε a ≠ ε b ∧ p b).card := fun p _ ↦ by
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter p) (fun b ↦ ε a = ε b)]
    simp only [Finset.filter_filter, and_comm]
  simp only [twoRhoOn_def, true_and]
  have h1 := hcard (fun b ↦ l b < l a)
  have h2 := hcard (fun b ↦ l a < l b)
  omega

end TauCeti
