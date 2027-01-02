/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev
import TauCeti.Data.Fin.Rev

/-!
# Pairs of indices exchanged by the reversal

The reversal `i ↦ i.rev` of `Fin N` exchanges `⌊N / 2⌋` pairs of indices and fixes one index if `N`
is odd. This file indexes the pairs by their smaller elements, `TauCeti.ReversalPair N`, and groups
products over `Fin N` by pairs. A function on the pairs extends to `Fin N` with inverse values at
the two elements of each pair and the value `1` at the fixed index.

## Main definitions

* `TauCeti.ReversalPair`: the pairs of indices of `Fin N` exchanged by the reversal.
* `TauCeti.reversalPairExtend`: the extension of a function on the pairs to `Fin N`, with inverse
  values at the two elements of a pair, and its additive version `TauCeti.reversalPairNegExtend`.

## Main results

* `TauCeti.card_reversalPair`: there are `⌊N / 2⌋` pairs.
* `TauCeti.prod_eq_prod_reversalPair_mul`: products over `Fin N`, grouped by pairs.
* `TauCeti.reversalPairExtend_comp_coe`: a function with inverse values at the two elements of each
  pair, and with value `1` at a fixed index, is the extension of its restriction.
-/

public section

open Finset

namespace TauCeti

/-- The pairs `{i, i.rev}` of distinct indices in `Fin N` exchanged by the reversal, each
represented by its smaller element. -/
abbrev ReversalPair (N : ℕ) : Type := {i : Fin N // i < i.rev}

variable {N : ℕ}

/-- There are no such pairs for `N ≤ 1`. -/
theorem isEmpty_reversalPair (hN : N ≤ 1) : IsEmpty (ReversalPair N) :=
  ⟨fun i ↦ by have := i.property; rw [Fin.lt_def, Fin.val_rev] at this; omega⟩

/-- The number of indices of `Fin N` fixed by the reversal is the parity of `N`. -/
theorem card_filter_rev_eq_self (N : ℕ) : #{i : Fin N | i.rev = i} = N % 2 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [Nat.mul_mod_right, card_eq_zero, filter_eq_empty_iff]
    exact fun i _ hi ↦ i.ne_rev_of_even (even_two_mul m) hi.symm
  · simp [Fin.rev_eq_self_iff_eq_mid, filter_eq', Nat.add_mod]

/-- A product over `Fin N` is the product over the pairs exchanged by the reversal, times the
product over the indices that the reversal fixes. -/
theorem prod_eq_prod_reversalPair_mul {M : Type*} [CommMonoid M] (f : Fin N → M) :
    ∏ i, f i = (∏ i : ReversalPair N, f i * f (i : Fin N).rev) * ∏ i with i.rev = i, f i := by
  have hgt : ∏ i : Fin N with i.rev < i, f i = ∏ i : Fin N with i < i.rev, f i.rev :=
    prod_nbij' Fin.rev Fin.rev (by simp) (by simp) (by simp) (by simp) (by simp)
  have hge : ∏ i : Fin N with ¬ i < i.rev, f i =
      (∏ i : Fin N with i.rev < i, f i) * ∏ i with i.rev = i, f i := by
    rw [← prod_filter_mul_prod_filter_not (filter (fun i : Fin N ↦ ¬ i < i.rev) univ)
      (fun i ↦ i.rev < i), filter_filter, filter_filter]
    congr 2 <;> ext i <;> simp only [mem_filter_univ] <;> grind
  rw [prod_mul_distrib, ← prod_subtype (filter (fun i : Fin N ↦ i < i.rev) univ) (by simp) f,
    ← prod_subtype (filter (fun i : Fin N ↦ i < i.rev) univ) (by simp) fun i ↦ f i.rev, ← hgt,
    mul_assoc, ← hge, prod_filter_mul_prod_filter_not]

/-- The reversal exchanges `⌊N / 2⌋` pairs of indices of `Fin N`. -/
theorem card_reversalPair (N : ℕ) : Fintype.card (ReversalPair N) = N / 2 := by
  have h := prod_eq_prod_reversalPair_mul fun _ : Fin N ↦ Multiplicative.ofAdd 1
  have h' : N = Fintype.card (ReversalPair N) * 2 + N % 2 := by
    simpa [prod_const, card_filter_rev_eq_self, ← ofAdd_add, ← ofAdd_nsmul] using h
  omega

/-! ### Extending a function on the pairs -/

/-- The value at `i : Fin N` of the antisymmetric extension of a function on the pairs: `f p` at the
smaller element of the pair `p`, `(f p)⁻¹` at the larger one, and `1` at the fixed index. -/
@[to_additive reversalPairNegExtend /-- The value at `i : Fin N` of the antisymmetric extension of a
function on the pairs: `f p` at the smaller element of the pair `p`, `-f p` at the larger one, and
`0` at the fixed index. -/]
def reversalPairExtend {G : Type*} [One G] [Inv G] (f : ReversalPair N → G) (i : Fin N) : G :=
  if h : i < i.rev then f ⟨i, h⟩ else
    if h' : i.rev < i then (f ⟨i.rev, by rwa [Fin.rev_rev]⟩)⁻¹ else 1

section Extend

variable {G : Type*}

/-- On the smaller elements of the pairs, the extension is the given function. -/
@[to_additive (attr := simp) reversalPairNegExtend_coe /-- On the smaller elements of the pairs, the
extension is the given function. -/]
theorem reversalPairExtend_coe [One G] [Inv G] (f : ReversalPair N → G) (i : ReversalPair N) :
    reversalPairExtend f i = f i := by
  rw [reversalPairExtend, dite_eq_left i.property]

/-- On the larger elements of the pairs, the extension is the inverse of the given function. -/
@[to_additive (attr := simp) reversalPairNegExtend_rev_coe /-- On the larger elements of the pairs,
the extension is the negative of the given function. -/]
theorem reversalPairExtend_rev_coe [One G] [Inv G] (f : ReversalPair N → G) (i : ReversalPair N) :
    reversalPairExtend f (i : Fin N).rev = (f i)⁻¹ := by
  simp [reversalPairExtend, i.property, i.property.not_gt]

/-- The extension is `1` at an index fixed by the reversal. -/
@[to_additive reversalPairNegExtend_of_rev_eq /-- The extension is `0` at an index fixed by the
reversal. -/]
theorem reversalPairExtend_of_rev_eq [One G] [Inv G] (f : ReversalPair N → G) {i : Fin N}
    (h : i.rev = i) : reversalPairExtend f i = 1 := by
  rw [reversalPairExtend, dite_eq_right (by simp [h]), dite_eq_right (by simp [h])]

/-- The extension takes inverse values at the two elements of a pair, if the inversion is an
involution that fixes `1`. -/
@[to_additive (attr := simp) reversalPairNegExtend_rev /-- The extension takes opposite values at
the two elements of a pair, if the negation is an involution that fixes `0`. -/]
theorem reversalPairExtend_rev [One G] [InvolutiveInv G] (h₁ : (1 : G)⁻¹ = 1)
    (f : ReversalPair N → G) (i : Fin N) :
    reversalPairExtend f i.rev = (reversalPairExtend f i)⁻¹ := by
  obtain h | h | h := lt_trichotomy i i.rev
  · simp [reversalPairExtend, h, h.not_gt]
  · rw [reversalPairExtend_of_rev_eq f h.symm, ← h, reversalPairExtend_of_rev_eq f h.symm, h₁]
  · simp [reversalPairExtend, h, h.not_gt]

/-- A function with inverse values at the two elements of each pair, and with value `1` at a fixed
index, is the extension of its restriction. -/
@[to_additive reversalPairNegExtend_comp_coe /-- A function with opposite values at the two elements
of each pair, and with value `0` at a fixed index, is the extension of its restriction. -/]
theorem reversalPairExtend_comp_coe [One G] [Inv G] {f : Fin N → G}
    (h : ∀ i, f i.rev = (f i)⁻¹) (h' : ∀ i, i.rev = i → f i = 1) :
    reversalPairExtend (fun i : ReversalPair N ↦ f i) = f := by
  funext i
  obtain hi | hi | hi := lt_trichotomy i i.rev
  · exact reversalPairExtend_coe _ ⟨i, hi⟩
  · rw [reversalPairExtend_of_rev_eq _ hi.symm, h' i hi.symm]
  · rw [reversalPairExtend, dite_eq_right hi.not_gt, dite_eq_left hi, ← h, Fin.rev_rev]

/-- The extension is multiplicative in the function. -/
@[to_additive reversalPairNegExtend_add /-- The extension is additive in the function. -/]
theorem reversalPairExtend_mul [DivisionCommMonoid G] (f g : ReversalPair N → G) (i : Fin N) :
    reversalPairExtend (f * g) i = reversalPairExtend f i * reversalPairExtend g i := by
  simp only [reversalPairExtend]
  split_ifs <;> simp [mul_comm]

/-- Group homomorphisms commute with the extension. -/
@[to_additive map_reversalPairNegExtend /-- Homomorphisms of additive groups commute with the
extension. -/]
theorem map_reversalPairExtend {H F : Type*} [Group G] [DivisionMonoid H] [FunLike F G H]
    [MonoidHomClass F G H] (φ : F) (f : ReversalPair N → G) (i : Fin N) :
    φ (reversalPairExtend f i) = reversalPairExtend (φ ∘ f) i := by
  simp only [reversalPairExtend]
  split_ifs <;> simp

end Extend

end TauCeti
