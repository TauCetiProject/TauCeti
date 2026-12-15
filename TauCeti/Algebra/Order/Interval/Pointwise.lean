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

Under the hypotheses with which Mathlib defines each operation, interval multiplication, addition
and subtraction are monotone in both arguments for the inclusion order `≤` of intervals,
and the product, respectively sum, of an element of `s` and an element of `t` lies in `s * t`,
respectively `s + t`. Mathlib has the membership lemmas for subtraction and division,
`NonemptyInterval.sub_mem_sub` and `NonemptyInterval.div_mem_div`.

Over a preordered commutative monoid with monotone multiplication (`IsOrderedMonoid`), the endpoint
projections and the point interval map are monoid homomorphisms. Hence the endpoints of a finite
product of intervals are the products of the endpoints, a finite product of point intervals is the
point interval of the product, and a finite product of elements of intervals lies in the product of
the intervals. The same holds for finite sums over a preordered commutative additive monoid with
monotone addition (`IsOrderedAddMonoid`), which is the case used in interval arithmetic over `ℝ`.

## Main definitions

* `NonemptyInterval.fstMonoidHom`, `NonemptyInterval.sndMonoidHom`: the endpoint projections, as
  monoid homomorphisms, with additive versions `NonemptyInterval.fstAddMonoidHom` and
  `NonemptyInterval.sndAddMonoidHom`.
* `NonemptyInterval.pureMonoidHom`: the point interval map, as a monoid homomorphism, with additive
  version `NonemptyInterval.pureAddMonoidHom`.

## Main results

* `NonemptyInterval.mul_mem_mul`, `NonemptyInterval.add_mem_add`: if `a ∈ s` and `b ∈ t`, then
  `a * b ∈ s * t`, respectively `a + b ∈ s + t`.
* `NonemptyInterval.mul_le_mul`, `NonemptyInterval.add_le_add`, `NonemptyInterval.sub_le_sub`: if
  `s₁ ≤ t₁` and `s₂ ≤ t₂`, then `s₁ * s₂ ≤ t₁ * t₂`, and the same for `+` and `-`.
* `NonemptyInterval.fst_prod`, `NonemptyInterval.snd_prod`: the endpoints of a finite product of
  intervals are the products of the endpoints.
* `NonemptyInterval.fst_sum`, `NonemptyInterval.snd_sum`: the endpoints of a finite sum of
  intervals are the sums of the endpoints.
* `NonemptyInterval.prod_pure`, `NonemptyInterval.sum_pure`: a finite product, respectively sum, of
  point intervals is the point interval of the product, respectively sum.
* `TauCeti.prod_mem_prod`, `TauCeti.sum_mem_sum`: a finite product, respectively sum, of elements
  of intervals lies in the product, respectively sum, of the intervals.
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

section Preorder

variable {α : Type*} [Preorder α]

/-- The product of an element of `s` and an element of `t` lies in `s * t`. -/
@[to_additive /-- The sum of an element of `s` and an element of `t` lies in `s + t`. -/]
theorem mul_mem_mul [Mul α] [MulLeftMono α] [MulRightMono α] {s t : NonemptyInterval α}
    {a b : α} (ha : a ∈ s) (hb : b ∈ t) : a * b ∈ s * t := by
  rw [mem_def] at ha hb ⊢
  rw [fst_mul, snd_mul]
  exact ⟨mul_le_mul' ha.1 hb.1, mul_le_mul' ha.2 hb.2⟩

/-- Interval multiplication is monotone in both arguments for the inclusion order: if `s₁ ≤ t₁` and
`s₂ ≤ t₂`, then `s₁ * s₂ ≤ t₁ * t₂`. -/
@[to_additive /-- Interval addition is monotone in both arguments for the inclusion order: if
`s₁ ≤ t₁` and `s₂ ≤ t₂`, then `s₁ + s₂ ≤ t₁ + t₂`. -/]
protected theorem mul_le_mul [Mul α] [MulLeftMono α] [MulRightMono α]
    {s₁ s₂ t₁ t₂ : NonemptyInterval α} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) : s₁ * s₂ ≤ t₁ * t₂ := by
  rw [le_def] at h₁ h₂ ⊢
  rw [fst_mul, fst_mul, snd_mul, snd_mul]
  exact ⟨mul_le_mul' h₁.1 h₂.1, mul_le_mul' h₁.2 h₂.2⟩

/-- Interval subtraction is monotone in both arguments for the inclusion order: if `s₁ ≤ t₁` and
`s₂ ≤ t₂`, then `s₁ - s₂ ≤ t₁ - t₂`. -/
protected theorem sub_le_sub [AddCommSemigroup α] [Sub α] [OrderedSub α] [AddLeftMono α]
    {s₁ s₂ t₁ t₂ : NonemptyInterval α} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) : s₁ - s₂ ≤ t₁ - t₂ := by
  rw [le_def] at h₁ h₂ ⊢
  rw [fst_sub, fst_sub, snd_sub, snd_sub]
  exact ⟨tsub_le_tsub h₁.1 h₂.2, tsub_le_tsub h₁.2 h₂.1⟩

end Preorder

section CommMonoid

variable {α : Type*} [CommMonoid α] [Preorder α] [IsOrderedMonoid α]

/-- The lower endpoint of a nonempty interval, as a monoid homomorphism. -/
@[to_additive /-- The lower endpoint of a nonempty interval, as an additive monoid
homomorphism. -/]
def fstMonoidHom : NonemptyInterval α →* α where
  toFun X := X.fst
  map_one' := fst_one
  map_mul' := fst_mul

/-- The upper endpoint of a nonempty interval, as a monoid homomorphism. -/
@[to_additive /-- The upper endpoint of a nonempty interval, as an additive monoid
homomorphism. -/]
def sndMonoidHom : NonemptyInterval α →* α where
  toFun X := X.snd
  map_one' := snd_one
  map_mul' := snd_mul

/-- The point interval map, as a monoid homomorphism. -/
@[to_additive /-- The point interval map, as an additive monoid homomorphism. -/]
def pureMonoidHom : α →* NonemptyInterval α where
  toFun := pure
  map_one' := pure_one
  map_mul' a b := (pure_mul_pure a b).symm

/-- The homomorphism `fstMonoidHom` sends an interval to its lower endpoint. -/
@[to_additive (attr := simp) /-- The homomorphism `fstAddMonoidHom` sends an interval to its lower
endpoint. -/]
theorem fstMonoidHom_apply (X : NonemptyInterval α) : fstMonoidHom X = X.fst := (rfl)

/-- The homomorphism `sndMonoidHom` sends an interval to its upper endpoint. -/
@[to_additive (attr := simp) /-- The homomorphism `sndAddMonoidHom` sends an interval to its upper
endpoint. -/]
theorem sndMonoidHom_apply (X : NonemptyInterval α) : sndMonoidHom X = X.snd := (rfl)

/-- The homomorphism `pureMonoidHom` sends an element to its point interval. -/
@[to_additive (attr := simp) /-- The homomorphism `pureAddMonoidHom` sends an element to its point
interval. -/]
theorem pureMonoidHom_apply (a : α) : pureMonoidHom a = pure a := (rfl)

/-- The lower endpoint of a finite product of intervals is the product of the lower endpoints. -/
@[to_additive (attr := simp) /-- The lower endpoint of a finite sum of intervals is the sum of the
lower endpoints. -/]
theorem fst_prod {ι : Type*} (f : ι → NonemptyInterval α) (s : Finset ι) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst := by
  simpa only [fstMonoidHom_apply] using map_prod fstMonoidHom f s

/-- The upper endpoint of a finite product of intervals is the product of the upper endpoints. -/
@[to_additive (attr := simp) /-- The upper endpoint of a finite sum of intervals is the sum of the
upper endpoints. -/]
theorem snd_prod {ι : Type*} (f : ι → NonemptyInterval α) (s : Finset ι) :
    (∏ i ∈ s, f i).snd = ∏ i ∈ s, (f i).snd := by
  simpa only [sndMonoidHom_apply] using map_prod sndMonoidHom f s

/-- A finite product of point intervals is the point interval of the product. This is the direction
of Mathlib's simp lemma `NonemptyInterval.pure_mul_pure`. -/
@[to_additive (attr := simp) /-- A finite sum of point intervals is the point interval of the sum.
This is the direction of Mathlib's simp lemma `NonemptyInterval.pure_add_pure`. -/]
theorem prod_pure {ι : Type*} (f : ι → α) (s : Finset ι) :
    ∏ i ∈ s, pure (f i) = pure (∏ i ∈ s, f i) := by
  simpa only [pureMonoidHom_apply] using (map_prod pureMonoidHom f s).symm

end CommMonoid

end NonemptyInterval

namespace TauCeti

/-- A finite product of elements of intervals belongs to the product of those intervals. -/
@[to_additive /-- A finite sum of elements of intervals belongs to the sum of those intervals. -/]
theorem prod_mem_prod {α : Type*} [CommMonoid α] [Preorder α] [IsOrderedMonoid α]
    {ι : Type*} {s : Finset ι} {f : ι → α} {I : ι → NonemptyInterval α}
    (h : ∀ j ∈ s, f j ∈ I j) : (∏ j ∈ s, f j) ∈ ∏ j ∈ s, I j := by
  rw [NonemptyInterval.mem_def, NonemptyInterval.fst_prod, NonemptyInterval.snd_prod]
  exact ⟨Finset.prod_le_prod fun j hj ↦ (NonemptyInterval.mem_def.mp (h j hj)).1,
    Finset.prod_le_prod fun j hj ↦ (NonemptyInterval.mem_def.mp (h j hj)).2⟩

end TauCeti
