/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card

/-!
# Counting multisets of a fixed size with a side condition

Mathlib's `Sym.card_sym_eq_multichoose` counts all multisets of `n` elements of a finite type. This
file counts those without repetition and those containing every element of the type. It also counts
how often one element occurs in all of them.

## Main statements

* `Sym.natCard_nodup`: the multisets of `n` elements of `α` without repetition number `C(#α, n)`.
* `Sym.natCard_forall_mem`: the multisets of `n` elements of a finite type `α` containing every
  element of `α` number `multichoose(#α, n - #α)` if `#α ≤ n`, and there are none otherwise.
* `Sym.sum_count`: a given element of a finite type `α` occurs `C(#α + n - 1, #α)` times in all
  multisets of `n` elements together. By `Sym.prod_prod_map` this is the exponent of `∏ a, f a` in
  the product of all monomials of degree `n` in the values of `f`.
-/

public section

open Finset

namespace Sym

/-- The multisets of `n` elements of `α` without repetition are the `n`-element subsets of `α`, so
there are `C(#α, n)` of them. For infinite `α` both sides are `1` if `n = 0` and `0` otherwise. -/
theorem natCard_nodup (α : Type*) (n : ℕ) :
    Nat.card {s : Sym α n // (s : Multiset α).Nodup} = (Nat.card α).choose n := by
  rw [← Set.powersetCard.card]
  exact Nat.card_congr
    { toFun s := ⟨⟨s.val, s.property⟩,
        Set.powersetCard.mem_iff.2 (card_mk.trans s.val.card_coe)⟩
      invFun t := ⟨Sym.mk t.val.val ((card_val _).trans (Set.powersetCard.card_eq t)), by
        rw [Sym.coe_mk]; exact t.val.nodup⟩
      left_inv s := Subtype.ext (Sym.ext (Sym.coe_mk _ _))
      right_inv t := Subtype.ext <| eq_of_veq <| by dsimp only; rw [Sym.coe_mk] }

/-- The multisets of `n` elements of `α` containing every element of `α` are `univ` plus a
multiset of `n - #α` elements; there are none if `n < #α`. -/
theorem natCard_forall_mem (α : Type*) [Fintype α] (n : ℕ) :
    Nat.card {s : Sym α n // ∀ a, a ∈ (s : Multiset α)} =
      if Fintype.card α ≤ n then (Fintype.card α).multichoose (n - Fintype.card α) else 0 := by
  classical
  -- A multiset contains every element of `α` exactly when it contains `univ`.
  have hle (s : Multiset α) : (∀ a, a ∈ s) ↔ univ.val ≤ s := by
    rw [Multiset.le_iff_subset univ.nodup]
    exact ⟨fun h a _ => h a, fun h a => h (mem_univ a)⟩
  split_ifs with hn
  · rw [← Sym.card_sym_eq_multichoose, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun s := Sym.mk ((s.val : Multiset α) - univ.val) (by
          rw [Multiset.card_sub ((hle _).1 s.property), Sym.card_coe, card_val, card_univ])
        invFun t := ⟨Sym.mk (univ.val + (t : Multiset α)) (by rw [Multiset.card_add, Sym.card_coe,
          card_val, card_univ, Nat.add_sub_cancel' hn]), (hle _).2 (by
            rw [Sym.coe_mk]; exact Multiset.le_add_right _ _)⟩
        left_inv s := Subtype.ext <| Sym.ext <| by
          rw [Sym.coe_mk, Sym.coe_mk, add_tsub_cancel_of_le ((hle _).1 s.property)]
        right_inv t := Sym.ext <| by rw [Sym.coe_mk, Sym.coe_mk, add_tsub_cancel_left] }
  · have : IsEmpty {s : Sym α n // ∀ a, a ∈ (s : Multiset α)} := ⟨fun s => hn <| by
      have h := Multiset.card_le_card ((hle _).1 s.property)
      rwa [Sym.card_coe, card_val, card_univ] at h⟩
    exact Nat.card_of_isEmpty

/-- **The multiplicities of a point in the unordered tuples** add up to a binomial coefficient: over
all unordered `n`-tuples of elements of a type `α` with `r` elements, a given `a` occurs
`(r + n - 1).choose r` times. -/
theorem sum_count {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (a : α) :
    ∑ s : Sym α n, (s : Multiset α).count a =
      (Fintype.card α + n - 1).choose (Fintype.card α) := by
  -- All elements occur equally often, and there are `n` entries in each tuple.
  have hsymm (b : α) : ∑ s : Sym α n, (s : Multiset α).count b =
      ∑ s : Sym α n, (s : Multiset α).count a :=
    Fintype.sum_equiv (Sym.equivCongr (Equiv.swap a b)) _ _ fun s ↦ by
      simpa [Sym.equivCongr] using
        (Multiset.count_map_eq_count' _ (s : Multiset α) (Equiv.swap a b).injective b).symm
  have hsum : Fintype.card α * ∑ s : Sym α n, (s : Multiset α).count a =
      n * (Fintype.card α + n - 1).choose n := by
    rw [← Sym.card_sym_eq_choose, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_congr rfl fun b _ ↦ hsymm b, Finset.sum_comm]
    simp [mul_comm]
  have hα : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
  refine Nat.eq_of_mul_eq_mul_left hα (hsum.trans ?_)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one.2 hα
  cases n with
  | zero => simp [Nat.choose_eq_zero_of_lt (Nat.sub_lt hα one_pos)]
  | succ m =>
    rw [hr, show r + 1 + (m + 1) - 1 = r + m + 1 by omega, mul_comm, mul_comm (r + 1),
      ← Nat.add_one_mul_choose_eq, ← Nat.add_one_mul_choose_eq, Nat.choose_symm_add]

/-- **The product of all monomials of degree `n`** in the values of `f` on a type with `r` elements
is the power of `∏ a, f a` with exponent `(r + n - 1).choose r`. -/
theorem prod_prod_map {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M] (f : α → M) (n : ℕ) :
    ∏ s : Sym α n, ((s : Multiset α).map f).prod =
      (∏ a, f a) ^ (Fintype.card α + n - 1).choose (Fintype.card α) := by
  have h (s : Sym α n) : ((s : Multiset α).map f).prod = ∏ a, f a ^ (s : Multiset α).count a := by
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    rw [Multiset.count_eq_zero_of_notMem (by simpa using ha), pow_zero]
  simp_rw [h]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [Finset.prod_pow_eq_pow_sum, sum_count]

end Sym
