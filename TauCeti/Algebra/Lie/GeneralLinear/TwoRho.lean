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
* `TauCeti.twoRhoOn_sub_twoRhoOn`: for `l b ≤ l a` and `r a`, `r b` agreeing, the difference
  `twoRhoOn l r a - twoRhoOn l r b` counts the `r a`-related indices with values in `[l b, l a)`
  and in `(l b, l a]`.
* `TauCeti.twoRhoOn_lt_twoRhoOn`: for `l b < l a`, `r a b` and `r a`, `r b` agreeing,
  `twoRhoOn l r b < twoRhoOn l r a`; for the universal relation, `2ρ` is strictly monotone along
  `l`.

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


/-- For a linearly ordered `l : n → α` with `l b ≤ l a` and relations `r a`, `r b` that agree,
`twoRhoOn l r a - twoRhoOn l r b` is the number of `r a`-related indices with `l`-values in
`[l b, l a)` plus the number with `l`-values in `(l b, l a]`. -/
theorem twoRhoOn_sub_twoRhoOn {α : Type*} [LinearOrder α] (l : n → α) (r : n → n → Prop)
    [DecidableRel r] {a b : n} (hr : ∀ c, r a c ↔ r b c) (hab : l b ≤ l a) :
    twoRhoOn l r a - twoRhoOn l r b =
      ((Finset.univ.filter fun c ↦ r a c ∧ l b ≤ l c ∧ l c < l a).card : ℤ) +
        (Finset.univ.filter fun c ↦ r a c ∧ l b < l c ∧ l c ≤ l a).card := by
  classical
  have hL : (Finset.univ.filter fun c ↦ r a c ∧ l c < l a) =
      (Finset.univ.filter fun c ↦ r b c ∧ l c < l b) ∪
        Finset.univ.filter fun c ↦ r a c ∧ l b ≤ l c ∧ l c < l a := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ← hr]
    grind
  have hR : (Finset.univ.filter fun c ↦ r b c ∧ l b < l c) =
      (Finset.univ.filter fun c ↦ r a c ∧ l a < l c) ∪
        Finset.univ.filter fun c ↦ r a c ∧ l b < l c ∧ l c ≤ l a := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ← hr]
    grind
  rw [twoRhoOn_def, twoRhoOn_def, hL, hR,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun c h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; grind),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun c h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; grind)]
  omega

/-- For a preordered `l : n → α` with `l b < l a`, `b` related to `a`, and relations `r a`, `r b`
that agree, `twoRhoOn l r b < twoRhoOn l r a`: on a class of `r`, the weight `twoRhoOn l r` is
strictly monotone along `l`. For the universal relation, `2ρ` is strictly monotone along `l`. -/
theorem twoRhoOn_lt_twoRhoOn {α : Type*} [Preorder α] [DecidableLT α] (l : n → α)
    (r : n → n → Prop) [DecidableRel r] {a b : n} (hr : ∀ c, r a c ↔ r b c) (hab : r a b)
    (h : l b < l a) : twoRhoOn l r b < twoRhoOn l r a := by
  have hlt : (Finset.univ.filter fun c ↦ r b c ∧ l c < l b).card <
      (Finset.univ.filter fun c ↦ r a c ∧ l c < l a).card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c hc ↦ ?_).2
      ⟨b, by simp [hab, h], by simp⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨(hr c).2 hc.1, hc.2.trans h⟩
  have hle : (Finset.univ.filter fun c ↦ r a c ∧ l a < l c).card ≤
      (Finset.univ.filter fun c ↦ r b c ∧ l b < l c).card :=
    Finset.card_le_card fun c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ⟨(hr c).1 hc.1, h.trans hc.2⟩
  rw [twoRhoOn_def, twoRhoOn_def]
  omega

end TauCeti
