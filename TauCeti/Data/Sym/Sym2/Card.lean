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

For a map `f : α → β`, the unordered pairs of distinct elements with the same image under `f`
come from the ordered ones (`Sym2.preimage_mk_uncurry_setOf_not_isDiag_and_isDiag_map`), so
there are finitely many of them exactly when there are finitely many ordered ones, and twice their
number is the number of ordered ones.

## Main results

* `Sym2.two_mul_ncard`: the count for a finite set of unordered pairs.
* `Sym2.two_mul_ncard_setOf_not_isDiag_and_isDiag_map`: twice the number of unordered pairs of
  distinct elements with the same image under a map is the number of ordered ones.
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

variable {β : Type*}

/-- The ordered pairs underlying the unordered pairs of distinct elements with the same image under
`f` are the ordered pairs of distinct elements with the same image. -/
theorem preimage_mk_uncurry_setOf_not_isDiag_and_isDiag_map (f : α → β) :
    Sym2.mk.uncurry ⁻¹' {z : Sym2 α | ¬z.IsDiag ∧ (z.map f).IsDiag} =
      {q : α × α | q.1 ≠ q.2 ∧ f q.1 = f q.2} := by
  ext ⟨x, y⟩
  simp

/-- There are finitely many unordered pairs of distinct elements with the same image under `f`
exactly when there are finitely many ordered ones. -/
theorem finite_setOf_not_isDiag_and_isDiag_map_iff (f : α → β) :
    {z : Sym2 α | ¬z.IsDiag ∧ (z.map f).IsDiag}.Finite ↔
      {q : α × α | q.1 ≠ q.2 ∧ f q.1 = f q.2}.Finite := by
  rw [← preimage_mk_uncurry_setOf_not_isDiag_and_isDiag_map]
  exact ⟨fun h ↦ h.preimage' fun z _ ↦ z.finite_mk_fiber, fun h ↦ .of_preimage h mk_surjective⟩

/-- Twice the number of unordered pairs of distinct elements with the same image under `f` is the
number of ordered ones. Both sides are `0` when there are infinitely many. -/
theorem two_mul_ncard_setOf_not_isDiag_and_isDiag_map (f : α → β) :
    2 * {z : Sym2 α | ¬z.IsDiag ∧ (z.map f).IsDiag}.ncard =
      {q : α × α | q.1 ≠ q.2 ∧ f q.1 = f q.2}.ncard := by
  by_cases h : {z : Sym2 α | ¬z.IsDiag ∧ (z.map f).IsDiag}.Finite
  · have hdiag : diag ⁻¹' {z : Sym2 α | ¬z.IsDiag ∧ (z.map f).IsDiag} = ∅ := by
      ext
      simp
    rw [two_mul_ncard h, preimage_mk_uncurry_setOf_not_isDiag_and_isDiag_map, hdiag,
      Set.ncard_empty, add_zero]
  · rw [Set.Infinite.ncard h,
      Set.Infinite.ncard ((finite_setOf_not_isDiag_and_isDiag_map_iff f).not.1 h)]

end Sym2
