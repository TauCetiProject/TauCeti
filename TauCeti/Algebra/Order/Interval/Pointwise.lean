/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Basic
public import TauCeti.Algebra.Order.Group.Pointwise.Interval

/-!
# Exact pointwise operations on closed intervals

The lemmas `NonemptyInterval.coe_mul`, `NonemptyInterval.coe_add`, `NonemptyInterval.coe_inv`,
`NonemptyInterval.coe_neg`, `NonemptyInterval.coe_div`, and `NonemptyInterval.coe_sub` identify
the endpoint formulas with the corresponding pointwise sets. Products and sums use
`Set.Icc_mul_Icc_of_semilatticeSup` and `Set.Icc_add_Icc_of_semilatticeSup`. For addition and
subtraction in interval arithmetic, see S. M. Rump, *Verification methods*, Acta Numerica
19 (2010), §5.2.
-/

public section

open scoped Pointwise

namespace NonemptyInterval

/-- The closed interval `X * Y` consists exactly of the products of an element of `X`
and an element of `Y`. -/
@[to_additive (attr := simp) /-- The closed interval `X + Y` consists exactly of the sums
of an element of `X` and an element of `Y`. -/]
theorem coe_mul {α : Type*} [CommMonoid α] [SemilatticeSup α] [IsOrderedCancelMonoid α]
    [ExistsMulOfLE α] (X Y : NonemptyInterval α) :
    ((X * Y : NonemptyInterval α) : Set α) = (X : Set α) * (Y : Set α) := by
  simp only [coe_def, fst_mul, snd_mul]
  exact (Set.Icc_mul_Icc_of_semilatticeSup X.fst_le_snd Y.fst_le_snd).symm

/-- Inverting a nonempty closed interval inverts its underlying set pointwise. -/
@[to_additive (attr := simp) /-- Negating a nonempty closed interval negates its underlying set. -/]
theorem coe_inv {α : Type*} [CommGroup α] [PartialOrder α] [IsOrderedMonoid α]
    (Y : NonemptyInterval α) :
    ((Y⁻¹ : NonemptyInterval α) : Set α) = (Y : Set α)⁻¹ := by
  rw [coe_def, coe_def, fst_inv, snd_inv, Set.inv_Icc]

/-- The closed interval `X / Y` consists exactly of the quotients of an element of `X`
by an element of `Y`. -/
@[simp]
theorem coe_div {α : Type*} [CommGroup α] [SemilatticeSup α] [IsOrderedMonoid α]
    (X Y : NonemptyInterval α) :
    ((X / Y : NonemptyInterval α) : Set α) = (X : Set α) / (Y : Set α) := by
  rw [div_eq_mul_inv, coe_mul, coe_inv, ← div_eq_mul_inv]

/-- The closed interval `X - Y` consists exactly of the differences of an element of `X`
and an element of `Y`. -/
@[simp]
theorem coe_sub {α : Type*} [AddCommGroup α] [SemilatticeSup α] [IsOrderedAddMonoid α]
    (X Y : NonemptyInterval α) :
    ((X - Y : NonemptyInterval α) : Set α) = (X : Set α) - (Y : Set α) := by
  rw [sub_eq_add_neg, coe_add, coe_neg, ← sub_eq_add_neg]

/-- A finite sum of elements of intervals belongs to the sum of those intervals. -/
theorem sum_mem_sum {α : Type*} [AddCommMonoid α] [Preorder α] [IsOrderedAddMonoid α]
    {ι : Type*} {s : Finset ι} {f : ι → α} {I : ι → NonemptyInterval α}
    (h : ∀ j ∈ s, f j ∈ I j) : (∑ j ∈ s, f j) ∈ ∑ j ∈ s, I j := by
  -- Both endpoint projections are additive, so the endpoints of the sum are the sums of the
  -- endpoints.
  have hfst := map_sum (⟨⟨fun X ↦ X.fst, fst_zero⟩, fst_add⟩ : NonemptyInterval α →+ α) I s
  have hsnd := map_sum (⟨⟨fun X ↦ X.snd, snd_zero⟩, snd_add⟩ : NonemptyInterval α →+ α) I s
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hfst hsnd
  rw [mem_def, hfst, hsnd]
  exact ⟨Finset.sum_le_sum fun j hj ↦ (mem_def.mp (h j hj)).1,
    Finset.sum_le_sum fun j hj ↦ (mem_def.mp (h j hj)).2⟩

end NonemptyInterval
