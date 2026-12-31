/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2.Card
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Counting sets of unordered pairs

An unordered pair `s(a, b)` comes from the two ordered pairs `(a, b)` and `(b, a)` if `a ≠ b`, and
from the single ordered pair `(a, a)` if `a = b`. So twice the number of elements of a finite set
`S` of unordered pairs is the number of ordered pairs `(a, b)` with `s(a, b) ∈ S` plus the number of
elements `a` with `s(a, a) ∈ S`.

Mathlib has the cases where `S` is the set of all unordered pairs (`Sym2.two_mul_cardinalMk_sym2`)
and where `S` contains no pair `s(a, a)` (`Sym2.cardinalMk_prod_eq_two_mul_cardinalMk_fromRel`).

For the unordered pairs related by a symmetric irreflexive relation, such as the double points of a
map, the last case is restated here with `Set.ncard`.

## Main results

* `Sym2.two_mul_ncard`: the count for a finite set of unordered pairs.
* `Sym2.two_mul_ncard_fromRel`: twice the number of unordered pairs related by a symmetric
  irreflexive relation is the number of ordered ones.
-/

public section

namespace Sym2

variable {α : Type*}

/-- Twice the number of elements of a finite set `S` of unordered pairs is the number of ordered
pairs `(a, b)` with `s(a, b) ∈ S` plus the number of elements `a` with `s(a, a) ∈ S`. -/
theorem two_mul_ncard {S : Set (Sym2 α)} (hS : S.Finite) :
    2 * S.ncard = (Sym2.mk.uncurry ⁻¹' S).ncard + (diag ⁻¹' S).ncard := by
  classical
  lift S to Finset (Sym2 α) using hS
  have hmk : (Sym2.mk.uncurry ⁻¹' (S : Set (Sym2 α))).ncard =
      ∑ z ∈ S, if z.IsDiag then 1 else 2 := by
    rw [← Nat.card_coe_set_eq,
      Finset.card_preimage_eq_sum_card_image_eq fun z _ ↦ z.finite_mk_fiber]
    -- `Nat.card {a // f a = z}` is `(f ⁻¹' {z}).ncard` by definition.
    exact Finset.sum_congr rfl fun z _ ↦ z.ncard_mk_fiber
  have hdiag : (diag ⁻¹' (S : Set (Sym2 α))).ncard = ∑ z ∈ S, if z.IsDiag then 1 else 0 := by
    rw [← Set.ncard_image_of_injective _ diag_injective, Set.image_preimage_eq_inter_range,
      range_diag, ← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  rw [hmk, hdiag, ← Finset.sum_add_distrib, Set.ncard_coe_finset, mul_comm]
  exact (Finset.sum_const_nat fun z _ ↦ by split_ifs <;> rfl).symm

/-- Twice the number of unordered pairs related by a symmetric irreflexive relation `r` is the
number of ordered ones. Both sides are `0` when there are infinitely many. This is the `Set.ncard`
form of `Sym2.cardinalMk_prod_eq_two_mul_cardinalMk_fromRel`. -/
theorem two_mul_ncard_fromRel {r : α → α → Prop} [Std.Irrefl r] (sym : Std.Symm r) :
    2 * (fromRel sym).ncard = {p : α × α | r p.1 p.2}.ncard := by
  have h := congrArg Cardinal.toNat (cardinalMk_prod_eq_two_mul_cardinalMk_fromRel sym)
  rw [Cardinal.toNat_mul, Cardinal.toNat_ofNat, Cardinal.toNat_mk, Cardinal.toNat_mk,
    Nat.card_coe_set_eq] at h
  rw [← h, Set.ncard_ofPred]

end Sym2
