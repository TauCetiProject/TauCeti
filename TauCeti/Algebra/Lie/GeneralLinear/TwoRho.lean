/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic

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
* `TauCeti.twoRhoOn_subtype`: on a class `p` of indices whose `r`-related indices are those of
  `p`, the full weight of the restriction of `l` to `p` is the `r`-weight of `l`.
* `TauCeti.twoRhoOn_sub_twoRhoOn`: for `l b ≤ l a` and `r a`, `r b` agreeing, the difference
  `twoRhoOn l r a - twoRhoOn l r b` counts the `r a`-related indices with values in `[l b, l a)`
  and in `(l b, l a]`.
* `TauCeti.prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq`: for `d` with nonzero entries, the
  product over all pairs of the ratio of `d` at the index with the larger value of `l` to `d` at
  the other index is `(∏ a, d a ^ twoRhoOn l ⊤ a) ^ 2`.

## Provenance

Adapted from `New.twoRho`, `New.twoRho_neg`, `New.abs_twoRho_le`, and the compact/noncompact split
inside `New.two_mul_lowestKType` in `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to an
arbitrary decidable relation `r` and ordering map `l : n → α`. The product identity
`TauCeti.prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq` is adapted from
`New.prod_prod_ite_div_eq_prod_zpow_twoRho_sq` in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from grh-lean),
for any commutative group with zero in place of `ℝ` and without injectivity of `l`. The restriction
lemma `TauCeti.twoRhoOn_subtype` is adapted from `New.twoRho_subtype` in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of `grh-lean` at `72fead1`, stated
here for an arbitrary decidable relation `r` and class of indices `p`.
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


/-- **Restriction to a class of indices.** Let `p` be a class of indices such that, for `a` in
`p`, the indices related to `a` by `r` are exactly those of `p` (for instance a sign block of
`ε`, with `r a b ↔ ε a = ε b`). Then on `p` the weight `2ρ` of all roots of the restriction of `l`
to `p` is the weight `2ρ_r` of `l`. -/
theorem twoRhoOn_subtype {α : Type*} [LT α] [DecidableLT α] (l : n → α) (r : n → n → Prop)
    [DecidableRel r] {p : n → Prop} [DecidablePred p] (hr : ∀ a b, p a → (r a b ↔ p b))
    (a : {a // p a}) :
    twoRhoOn (fun b : {b // p b} ↦ l b) (fun _ _ ↦ True) a = twoRhoOn l r a := by
  have hcard (q : n → Prop) [DecidablePred q] :
      (Finset.univ.filter fun b : {b // p b} ↦ True ∧ q b).card =
        (Finset.univ.filter fun b ↦ r a b ∧ q b).card := by
    have hs : (Finset.univ.filter fun b : {b // p b} ↦ True ∧ q b) =
        (Finset.univ.filter q).subtype p := by
      ext b
      simp [Finset.mem_subtype]
    rw [hs, Finset.card_subtype, Finset.filter_filter]
    exact congrArg _ (Finset.filter_congr fun b _ ↦ by rw [hr a b a.property, and_comm])
  rw [twoRhoOn_def, twoRhoOn_def, hcard (l · < l a), hcard (l a < l ·)]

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

/-- Let `d` be a vector with nonzero entries. The product over all pairs `(a, b)` of the ratio of
`d` at the index with the larger value of `l` to `d` at the other index (of `d a / d b` when
`l a = l b`) is `(∏ a, d a ^ (2ρ) a) ^ 2`, where `2ρ = twoRhoOn l ⊤`. -/
theorem prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq {α G : Type*} [LinearOrder α]
    [CommGroupWithZero G] {l : n → α} {d : n → G} (hd : ∀ a, d a ≠ 0) :
    (∏ a : n, ∏ b : n, if l a < l b then d b / d a else d a / d b) =
      (∏ a : n, d a ^ twoRhoOn l (fun _ _ ↦ True) a) ^ 2 := by
  let r (a b : n) : G := (if l b < l a then d a else 1) / if l a < l b then d a else 1
  -- The ratios `d a / d b` with `l a = l b` multiply to `1`.
  let s (a b : n) : G := (if l a = l b then d a else 1) / if l a = l b then d b else 1
  have h_row (a : n) : d a ^ twoRhoOn l (fun _ _ ↦ True) a = ∏ b : n, r a b := by
    simp [r, twoRhoOn_def, zpow_sub₀ (hd a), Finset.prod_div_distrib, ← Finset.prod_filter]
  have h_pair (a b : n) :
      (if l a < l b then d b / d a else d a / d b) = r a b * r b a * s a b := by
    rcases lt_trichotomy (l a) (l b) with h_lt | h_eq | h_gt
    · simp [r, s, h_lt, h_lt.not_gt, h_lt.ne, div_eq_inv_mul]
    · simp [r, s, h_eq]
    · simp [r, s, h_gt, h_gt.not_gt, h_gt.ne', div_eq_mul_inv]
  have h_s : ∏ a : n, ∏ b : n, s a b = 1 := by
    have h_comm : (∏ a : n, ∏ b : n, if l a = l b then d b else 1) =
        ∏ a : n, ∏ b : n, if l a = l b then d a else 1 := by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ by
        simp only [@eq_comm _ (l b) (l a)]
    simp only [s, Finset.prod_div_distrib]
    rw [h_comm]
    exact div_self (Finset.prod_ne_zero_iff.2 fun a _ ↦ Finset.prod_ne_zero_iff.2 fun b _ ↦ by
      split_ifs <;> simp [hd])
  calc _ = (∏ a : n, ∏ b : n, r a b) * (∏ a : n, ∏ b : n, r b a) * ∏ a : n, ∏ b : n, s a b := by
        simp only [h_pair, Finset.prod_mul_distrib]
    _ = (∏ a : n, ∏ b : n, r a b) ^ 2 := by
        rw [h_s, mul_one, sq, Finset.prod_comm (f := fun a b : n ↦ r b a)]
    _ = _ := by simp only [h_row]

end TauCeti
