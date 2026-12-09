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

Over an ordered additive commutative monoid, the endpoint projections and the point interval map
are additive monoid homomorphisms. Hence the endpoints of a finite sum of intervals are the sums
of the endpoints, a finite sum of point intervals is the point interval of the sum, and a finite
sum of elements of intervals lies in the sum of the intervals.

## Main definitions

* `NonemptyInterval.fstAddMonoidHom`, `NonemptyInterval.sndAddMonoidHom`: the endpoint
  projections, as additive monoid homomorphisms.
* `NonemptyInterval.pureAddMonoidHom`: the point interval map, as an additive monoid homomorphism.

## Main results

* `NonemptyInterval.fst_sum`, `NonemptyInterval.snd_sum`: the endpoints of a finite sum of
  intervals are the sums of the endpoints.
* `NonemptyInterval.sum_pure`: a finite sum of point intervals is the point interval of the sum.
* `TauCeti.sum_mem_sum`: a finite sum of elements of intervals lies in the sum of the intervals.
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

section AddCommMonoid

variable {α : Type*} [AddCommMonoid α] [Preorder α] [IsOrderedAddMonoid α]

/-- The lower endpoint of a nonempty interval, as an additive monoid homomorphism. -/
def fstAddMonoidHom : NonemptyInterval α →+ α where
  toFun X := X.fst
  map_zero' := fst_zero
  map_add' := fst_add

/-- The upper endpoint of a nonempty interval, as an additive monoid homomorphism. -/
def sndAddMonoidHom : NonemptyInterval α →+ α where
  toFun X := X.snd
  map_zero' := snd_zero
  map_add' := snd_add

/-- The point interval map, as an additive monoid homomorphism. -/
def pureAddMonoidHom : α →+ NonemptyInterval α where
  toFun := pure
  map_zero' := pure_zero
  map_add' a b := (pure_add_pure a b).symm

@[simp]
theorem fstAddMonoidHom_apply (X : NonemptyInterval α) : fstAddMonoidHom X = X.fst := (rfl)

@[simp]
theorem sndAddMonoidHom_apply (X : NonemptyInterval α) : sndAddMonoidHom X = X.snd := (rfl)

@[simp]
theorem pureAddMonoidHom_apply (a : α) : pureAddMonoidHom a = pure a := (rfl)

/-- The lower endpoint of a finite sum of intervals is the sum of the lower endpoints. -/
@[simp]
theorem fst_sum {ι : Type*} (f : ι → NonemptyInterval α) (s : Finset ι) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  simpa only [fstAddMonoidHom_apply] using map_sum fstAddMonoidHom f s

/-- The upper endpoint of a finite sum of intervals is the sum of the upper endpoints. -/
@[simp]
theorem snd_sum {ι : Type*} (f : ι → NonemptyInterval α) (s : Finset ι) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  simpa only [sndAddMonoidHom_apply] using map_sum sndAddMonoidHom f s

/-- A finite sum of point intervals is the point interval of the sum. This is the direction of
Mathlib's simp lemma `NonemptyInterval.pure_add_pure`. -/
@[simp]
theorem sum_pure {ι : Type*} (f : ι → α) (s : Finset ι) :
    ∑ i ∈ s, pure (f i) = pure (∑ i ∈ s, f i) := by
  simpa only [pureAddMonoidHom_apply] using (map_sum pureAddMonoidHom f s).symm

end AddCommMonoid

end NonemptyInterval

namespace TauCeti

/-- A finite sum of elements of intervals belongs to the sum of those intervals. -/
theorem sum_mem_sum {α : Type*} [AddCommMonoid α] [Preorder α] [IsOrderedAddMonoid α]
    {ι : Type*} {s : Finset ι} {f : ι → α} {I : ι → NonemptyInterval α}
    (h : ∀ j ∈ s, f j ∈ I j) : (∑ j ∈ s, f j) ∈ ∑ j ∈ s, I j := by
  rw [NonemptyInterval.mem_def, NonemptyInterval.fst_sum, NonemptyInterval.snd_sum]
  exact ⟨Finset.sum_le_sum fun j hj ↦ (NonemptyInterval.mem_def.mp (h j hj)).1,
    Finset.sum_le_sum fun j hj ↦ (NonemptyInterval.mem_def.mp (h j hj)).2⟩

end TauCeti
