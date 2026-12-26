/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Products over finsets and subtypes

Over a finite type, the product of `f` splits as the product over a finset `s` times the product
over the subtype `{i // i ∉ s}` (`Finset.prod_mul_prod_subtype_notMem`). This is the form of
`Finset.prod_mul_prod_compl` in which the complement is a type, as it is when a family is
restricted to the indices outside `s`. The additive form is `Finset.sum_add_sum_subtype_notMem`.

The product over an interval of a subtype `{x // p x}` of a locally finite order is the product
over the elements of the ambient interval that satisfy `p` (`Finset.prod_Icc_subtype`, with
additive form `Finset.sum_Icc_subtype`).
-/

public section

namespace Finset

/-- Over a finite type, the product over a finset `s` times the product over the subtype of
indices outside `s` is the product over all indices. -/
@[to_additive /-- Over a finite type, the sum over a finset `s` plus the sum over the subtype of
indices outside `s` is the sum over all indices. -/]
theorem prod_mul_prod_subtype_notMem {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (s : Finset ι) (f : ι → M) :
    (∏ i ∈ s, f i) * ∏ i : {i // i ∉ s}, f i = ∏ i, f i := by
  rw [prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  exact Fintype.prod_subtype_mul_prod_subtype (· ∈ s) f

/-- The product over an interval of a subtype is the product over the elements of the ambient
interval that lie in the subtype. The locally finite order on the subtype is arbitrary. -/
@[to_additive /-- The sum over an interval of a subtype is the sum over the elements of the ambient
interval that lie in the subtype. The locally finite order on the subtype is arbitrary. -/]
theorem prod_Icc_subtype {α M : Type*} [Preorder α] [LocallyFiniteOrder α] [CommMonoid M]
    {p : α → Prop} [DecidablePred p] [LocallyFiniteOrder (Subtype p)] (a b : Subtype p)
    (f : α → M) :
    ∏ y ∈ Icc a b, f y = ∏ y ∈ Icc (a : α) b with p y, f y := by
  rw [← prod_subtype_eq_prod_filter]
  congr 1
  ext y
  simp

end Finset
