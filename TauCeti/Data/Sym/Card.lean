/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card

/-!
# Counting multisets of a fixed size with a side condition

Mathlib's `Sym.card_sym_eq_multichoose` counts all multisets of `n` elements of a finite type. This
file counts those without repetition, and those containing every element of the type.

## Main statements

* `Sym.natCard_nodup`: the multisets of `n` elements of `α` without repetition number `C(#α, n)`.
* `Sym.natCard_forall_mem`: the multisets of `n` elements of a finite type `α` containing every
  element of `α` number `multichoose(#α, n - #α)` if `#α ≤ n`, and there are none otherwise.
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

end Sym
