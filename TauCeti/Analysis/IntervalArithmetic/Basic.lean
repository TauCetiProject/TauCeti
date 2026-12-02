/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Exact interval sums and differences

The set coercions of nonempty closed interval sums and differences are given by
`NonemptyInterval.coe_add` and `NonemptyInterval.coe_sub`, using pointwise set operations.
These are the endpoint rules for addition and subtraction in interval arithmetic
(S. M. Rump, *Verification methods*, Acta Numerica 19 (2010), §5.2).
-/

public section

open scoped Pointwise

namespace NonemptyInterval

/-- The closed interval `X + Y` consists exactly of the sums of an element of `X`
and an element of `Y`. -/
@[simp]
theorem coe_add {α : Type*} [AddCommMonoid α] [SemilatticeSup α] [IsOrderedCancelAddMonoid α]
    [ExistsAddOfLE α] (X Y : NonemptyInterval α) :
    ((X + Y : NonemptyInterval α) : Set α) = (X : Set α) + (Y : Set α) := by
  simp only [coe_def, fst_add, snd_add]
  refine Set.Subset.antisymm ?_ (Set.Icc_add_Icc_subset _ _ _ _)
  intro z ⟨hz₁, hz₂⟩
  -- Subtract the lower endpoints by writing each value as an offset.
  obtain ⟨u, hu₀, hX⟩ := exists_nonneg_add_of_le X.fst_le_snd
  obtain ⟨v, hv₀, hY⟩ := exists_nonneg_add_of_le Y.fst_le_snd
  obtain ⟨t, ht₀, rfl⟩ := exists_nonneg_add_of_le hz₁
  have ht : t ≤ u + v := by
    rwa [← add_le_add_iff_left (X.fst + Y.fst), add_add_add_comm, hX, hY]
  -- The excess of `t ⊔ u` over `u` is the part assigned to the second interval.
  obtain ⟨q, hq₀, hq⟩ := exists_nonneg_add_of_le (le_sup_right : u ≤ t ⊔ u)
  have hqv : q ≤ v :=
    (add_le_add_iff_left u).mp (hq ▸ sup_le ht (le_add_of_nonneg_right hv₀))
  have hqt : q ≤ t := (add_le_add_iff_left u).mp
    (hq ▸ sup_le (le_add_of_nonneg_left hu₀) (le_add_of_nonneg_right ht₀))
  obtain ⟨r, hr₀, hr⟩ := exists_nonneg_add_of_le hqt
  have hru : r ≤ u := (add_le_add_iff_left q).mp (by
    rw [hr, add_comm q u, hq]
    exact le_sup_left)
  exact Set.mem_add.mpr ⟨X.fst + r, ⟨le_add_of_nonneg_right hr₀, hX ▸ add_le_add_right hru _⟩,
    Y.fst + q, ⟨le_add_of_nonneg_right hq₀, hY ▸ add_le_add_right hqv _⟩,
    by rw [add_add_add_comm, add_comm r q, hr]⟩

/-- Negating a nonempty closed interval negates its underlying set. -/
@[simp]
theorem coe_neg {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    (Y : NonemptyInterval α) :
    ((-Y : NonemptyInterval α) : Set α) = -(Y : Set α) := by
  rw [coe_def, coe_def]
  exact (Set.neg_Icc _ _).symm

/-- The closed interval `X - Y` consists exactly of the differences of an element of `X`
and an element of `Y`. -/
@[simp]
theorem coe_sub {α : Type*} [AddCommGroup α] [SemilatticeSup α] [IsOrderedAddMonoid α]
    (X Y : NonemptyInterval α) :
    ((X - Y : NonemptyInterval α) : Set α) = (X : Set α) - (Y : Set α) := by
  rw [sub_eq_add_neg, coe_add, coe_neg, ← sub_eq_add_neg]

end NonemptyInterval
