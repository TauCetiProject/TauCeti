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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import TauCeti.Data.Finset.Basic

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
* `TauCeti.twoRhoOn_eq_of_lt_iff`: orderings agreeing on `r a`-related strict comparisons give the
  same `twoRhoOn` at `a`.
* `TauCeti.twoRhoOn_congr_rel`: relations agreeing at `a` give the same `twoRhoOn` at `a`.
* `TauCeti.twoRhoOn_neg`: negating `l` negates `twoRhoOn l r`.
* `TauCeti.abs_twoRhoOn_le_card_sub_one`, `TauCeti.abs_twoRhoOn_le`: the sharp bound
  `|twoRhoOn l r a| ≤ card n - 1` and its consequence `|twoRhoOn l r a| ≤ card n`.
* `TauCeti.even_twoRhoOn_top_add_card_sub_one`: for an injective ordering `o` into a linear order,
  `twoRhoOn o (fun _ _ ↦ True) a` has the parity of `card n - 1`.
* `TauCeti.twoRhoOn_comp`, `TauCeti.twoRhoOn_subtype`: the weight is computed on any set of
  indices containing those related to `a`; in particular `2ρ_r`, restricted to one class of `r`, is
  the weight `2ρ` of that class.
* `TauCeti.twoRhoOn_top_eq_add`: splitting `twoRhoOn` for the universal relation into same-block
  (`ε a = ε b`) and cross-block (`ε a ≠ ε b`) parts.
* `TauCeti.twoRhoOn_sub_twoRhoOn`, `TauCeti.two_le_twoRhoOn_sub_twoRhoOn`,
  `TauCeti.twoRhoOn_sub_twoRhoOn_le`: under `∀ c, r a c ↔ r b c`, the difference formula for
  `l b ≤ l a` and the lower bound `2` when `l b < l a` with `r a a` and `r a b`, together with the
  general upper bound `2 * (card n - 1)`.
* `TauCeti.twoRhoOn_top_injective`: for an injective ordering `l` into a linear order,
  `twoRhoOn l (fun _ _ ↦ True)` is injective.
* `TauCeti.sum_sum_filter_sub_eq_sum_twoRhoOn_smul`: for a symmetric relation, the sum of
  `ν a - ν b` over the related pairs with `l b < l a` is `∑ a, 2ρ_r a • ν a`.
* `TauCeti.sum_twoRhoOn_eq_zero`: for a symmetric relation the entries of `2ρ_r` sum to zero.
* `TauCeti.prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq`: for `d` with nonzero entries, the
  product over all pairs of the ratio of `d` at the index with the larger value of `l` to `d` at
  the other index is `(∏ a, d a ^ twoRhoOn l ⊤ a) ^ 2`.

## Provenance

Adapted from `New.twoRho`, `New.twoRho_neg`, `New.abs_twoRho_le`, and the compact/noncompact split
inside `New.two_mul_lowestKType` in `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to an
arbitrary decidable relation `r` and ordering map `l : n → α`. `TauCeti.twoRhoOn_comp` and
`TauCeti.twoRhoOn_subtype` are adapted in the same way from `New.twoRho_subtype` in
`grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of `grh-lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`. The product identity
`TauCeti.prod_prod_ite_div_eq_prod_zpow_twoRhoOn_sq` is adapted from
`New.prod_prod_ite_div_eq_prod_zpow_twoRho_sq` in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from grh-lean),
for any commutative group with zero in place of `ℝ` and without injectivity of `l`.
`TauCeti.sum_twoRhoOn_eq_zero` is adapted from `New.sum_twoRho_eq_zero` in
`src/Lib/DiscreteSeries/Theta/CasimirComparison.lean` of the same repository at the same commit.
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

/-- If two ordering maps `l₁` and `l₂` induce the same strict inequalities with `a` on all
`r a`-related indices, then `twoRhoOn l₁ r a = twoRhoOn l₂ r a`. -/
theorem twoRhoOn_eq_of_lt_iff {α β : Type*} [LT α] [DecidableLT α] [LT β] [DecidableLT β]
    {l₁ : n → α} {l₂ : n → β} {r : n → n → Prop} [DecidableRel r] {a : n}
    (hlt : ∀ b, r a b → (l₁ b < l₁ a ↔ l₂ b < l₂ a))
    (hgt : ∀ b, r a b → (l₁ a < l₁ b ↔ l₂ a < l₂ b)) :
    twoRhoOn l₁ r a = twoRhoOn l₂ r a := by
  rw [twoRhoOn_def, twoRhoOn_def,
    Finset.filter_congr fun b _ ↦ and_congr_right (hlt b),
    Finset.filter_congr fun b _ ↦ and_congr_right (hgt b)]

/-- If two relations `r` and `r'` relate `a` to the same indices, then
`twoRhoOn l r a = twoRhoOn l r' a`. -/
theorem twoRhoOn_congr_rel {α : Type*} [LT α] [DecidableLT α] (l : n → α) {r r' : n → n → Prop}
    [DecidableRel r] [DecidableRel r'] {a : n} (h : ∀ b, r a b ↔ r' a b) :
    twoRhoOn l r a = twoRhoOn l r' a := by
  simp only [twoRhoOn_def, h]

/-- Negating an ordered-group-valued ordering map `l` negates `twoRhoOn l r`. -/
@[simp]
theorem twoRhoOn_neg {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (l : n → α) (r : n → n → Prop) [DecidableRel r] (a : n) :
    twoRhoOn (-l) r a = -twoRhoOn l r a := by
  simp [twoRhoOn_def, Pi.neg_apply]

/-- Each entry of `twoRhoOn l r` has absolute value at most `Fintype.card n - 1`: the index `a`
itself either contributes to both filters (cancelling in the difference) or to neither. -/
theorem abs_twoRhoOn_le_card_sub_one {α : Type*} [LT α] [DecidableLT α] (l : n → α)
    (r : n → n → Prop) [DecidableRel r] (a : n) :
    |twoRhoOn l r a| ≤ (Fintype.card n : ℤ) - 1 := by
  by_cases ha : r a a ∧ l a < l a
  · have h1 : 1 ≤ (Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card :=
      Finset.card_pos.mpr ⟨a, by simp [ha]⟩
    have h2 : 1 ≤ (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card :=
      Finset.card_pos.mpr ⟨a, by simp [ha]⟩
    have h1' : (Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card ≤ Fintype.card n :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h2' : (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card ≤ Fintype.card n :=
      (Finset.card_filter_le _ _).trans (by simp)
    rw [twoRhoOn_def, abs_le]
    constructor <;> omega
  · have h1 : (Finset.univ.filter fun b ↦ r a b ∧ l b < l a).card < Fintype.card n :=
      Finset.card_lt_univ_of_notMem (x := a) (by simp [ha])
    have h2 : (Finset.univ.filter fun b ↦ r a b ∧ l a < l b).card < Fintype.card n :=
      Finset.card_lt_univ_of_notMem (x := a) (by simp [ha])
    rw [twoRhoOn_def, abs_le]
    constructor <;> omega

/-- Each entry of `twoRhoOn l r` has absolute value at most `Fintype.card n`. -/
theorem abs_twoRhoOn_le {α : Type*} [LT α] [DecidableLT α] (l : n → α) (r : n → n → Prop)
    [DecidableRel r] (a : n) :
    |twoRhoOn l r a| ≤ Fintype.card n :=
  (abs_twoRhoOn_le_card_sub_one l r a).trans (sub_le_self _ zero_le_one)

/-- For any injective ordering `o` into a linear order, `twoRhoOn o (fun _ _ ↦ True) a` has the
same parity as `Fintype.card n - 1`. -/
theorem even_twoRhoOn_top_add_card_sub_one {α : Type*} [LinearOrder α] {o : n → α}
    (ho : Function.Injective o) (a : n) :
    Even (twoRhoOn o (fun _ _ ↦ True) a + Fintype.card n - 1) := by
  have hcard : (Finset.univ.filter fun b : n ↦ o b < o a).card +
      (Finset.univ.filter fun b : n ↦ o a < o b).card + 1 = Fintype.card n := by
    simpa using Finset.card_filter_apply_lt_add_card_filter_apply_gt_add_one
      ho.injOn (Finset.mem_univ a)
  refine ⟨(Finset.univ.filter fun b : n ↦ o b < o a).card, ?_⟩
  simp only [twoRhoOn_def, true_and]
  omega

/-- Restriction along an injective map `f : m → n` whose image contains all indices `r`-related to
`f a`: the weight of `l ∘ f` at `a`, for the relation induced by `r`, is that of `l` at `f a`. -/
theorem twoRhoOn_comp {α m : Type*} [Fintype m] [LT α] [DecidableLT α] (l : n → α) {f : m → n}
    (hf : Function.Injective f) {r : n → n → Prop} [DecidableRel r] {r' : m → m → Prop}
    [DecidableRel r'] {a : m} (hr' : ∀ b, r' a b ↔ r (f a) (f b))
    (hr : ∀ c, r (f a) c → c ∈ Set.range f) :
    twoRhoOn (l ∘ f) r' a = twoRhoOn l r (f a) := by
  have hcard (q : n → Prop) [DecidablePred q] :
      (Finset.univ.filter fun b ↦ r' a b ∧ q (f b)).card =
        (Finset.univ.filter fun c ↦ r (f a) c ∧ q c).card := by
    refine Finset.card_bij (fun b _ ↦ f b) (by simp [hr']) (fun _ _ _ _ h ↦ hf h) fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨b, rfl⟩ := hr c hc.1
    exact ⟨b, by simpa [hr'] using hc, rfl⟩
  simp only [twoRhoOn_def, Function.comp_apply]
  rw [hcard fun c ↦ l c < l (f a), hcard fun c ↦ l (f a) < l c]

/-- If the indices `r`-related to `a` are those satisfying `p`, then `2ρ_r(a)` is the weight of `a`
for the restriction of `l` to `{i // p i}` and the universal relation. For `r i j ↔ ε i = ε j` this
computes `2ρ_r` on one class of `ε` by the restricted order alone. -/
theorem twoRhoOn_subtype {α : Type*} [LT α] [DecidableLT α] (l : n → α) {r : n → n → Prop}
    [DecidableRel r] {p : n → Prop} [DecidablePred p] (a : {i // p i})
    (hr : ∀ b, r a b ↔ p b) :
    twoRhoOn (fun i : {i // p i} ↦ l i) (fun _ _ ↦ True) a = twoRhoOn l r a :=
  twoRhoOn_comp l Subtype.val_injective (fun b ↦ by simp [hr, b.property])
    fun c hc ↦ ⟨⟨c, (hr c).1 hc⟩, rfl⟩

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

/-- For a preordered `l : n → α` with `l b < l a`, relations `r a` and `r b` that agree, and
`r a a`, `r a b`, we have `2 ≤ twoRhoOn l r a - twoRhoOn l r b`. -/
theorem two_le_twoRhoOn_sub_twoRhoOn {α : Type*} [Preorder α] [DecidableLT α] (l : n → α)
    (r : n → n → Prop) [DecidableRel r] {a b : n} (hr : ∀ c, r a c ↔ r b c)
    (hra : r a a) (hrb : r a b) (hab : l b < l a) :
    2 ≤ twoRhoOn l r a - twoRhoOn l r b := by
  have h1 : (Finset.univ.filter fun c ↦ r b c ∧ l c < l b).card <
      (Finset.univ.filter fun c ↦ r a c ∧ l c < l a).card := by
    have hlt := Finset.card_filter_apply_lt_lt_card_filter_apply_lt
      (s := Finset.univ.filter (r a)) (f := OrderDual.toDual ∘ l)
      (a := a) (b := b) (by simp [hrb]) (OrderDual.toDual_lt_toDual.mpr hab)
    simpa [Finset.filter_filter, hr] using hlt
  have h2 : (Finset.univ.filter fun c ↦ r a c ∧ l a < l c).card <
      (Finset.univ.filter fun c ↦ r b c ∧ l b < l c).card := by
    have hlt := Finset.card_filter_apply_lt_lt_card_filter_apply_lt
      (s := Finset.univ.filter (r a)) (f := l)
      (a := b) (b := a) (by simp [hra]) hab
    simpa [Finset.filter_filter, hr] using hlt
  rw [twoRhoOn_def, twoRhoOn_def]
  omega

/-- For any pair `(a, b)`, `twoRhoOn l r a - twoRhoOn l r b ≤ 2 * (Fintype.card n - 1)`. -/
theorem twoRhoOn_sub_twoRhoOn_le {α : Type*} [LT α] [DecidableLT α] (l : n → α)
    (r : n → n → Prop) [DecidableRel r] (a b : n) :
    twoRhoOn l r a - twoRhoOn l r b ≤ 2 * ((Fintype.card n : ℤ) - 1) := by
  have ha := (abs_le.mp (abs_twoRhoOn_le_card_sub_one l r a)).2
  have hb := (abs_le.mp (abs_twoRhoOn_le_card_sub_one l r b)).1
  omega

/-- For an injective ordering `l` into a linear order, the entries of
`2ρ = twoRhoOn l (fun _ _ ↦ True)` are pairwise distinct. -/
theorem twoRhoOn_top_injective {α : Type*} [LinearOrder α] {l : n → α} (hl : l.Injective) :
    (twoRhoOn l fun _ _ ↦ True).Injective := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne (hl.ne hne) with h | h <;>
  · have := two_le_twoRhoOn_sub_twoRhoOn l (fun _ _ ↦ True) (fun _ ↦ Iff.rfl) trivial trivial h
    omega

open Finset in
/-- For a symmetric relation `r`, the sum of `ν a - ν b` over the `r`-related pairs with
`l b < l a` is the pairing `∑ a, 2ρ_r a • ν a` of `ν` with `2ρ_r = twoRhoOn l r`. -/
theorem sum_sum_filter_sub_eq_sum_twoRhoOn_smul {α M : Type*} [LT α] [DecidableLT α]
    [AddCommGroup M] (l : n → α) (r : n → n → Prop) [DecidableRel r] (hr : ∀ a b, r a b → r b a)
    (ν : n → M) :
    ∑ a, ∑ b with r a b ∧ l b < l a, (ν a - ν b) = ∑ a, twoRhoOn l r a • ν a := by
  have hswap : ∑ a, ∑ b with r a b ∧ l b < l a, ν b = ∑ a, ∑ b with r a b ∧ l a < l b, ν a := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by simp only [Iff.intro (hr b a) (hr a b)]
  simp only [sum_sub_distrib, hswap, sum_const, twoRhoOn_def, sub_zsmul, natCast_zsmul,
    ← sub_eq_add_neg]

/-- For a symmetric relation `r`, the entries of `twoRhoOn l r` sum to zero. -/
theorem sum_twoRhoOn_eq_zero {α : Type*} [LT α] [DecidableLT α] (l : n → α)
    (r : n → n → Prop) [DecidableRel r] (hr : ∀ a b, r a b → r b a) :
    ∑ a, twoRhoOn l r a = 0 := by
  simpa using (sum_sum_filter_sub_eq_sum_twoRhoOn_smul l r hr fun _ ↦ (1 : ℤ)).symm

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
