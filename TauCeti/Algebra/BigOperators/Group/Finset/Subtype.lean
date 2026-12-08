/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Products over a finset and over the subtype of its complement

Over a finite type, the product of `f` splits as the product over a finset `s` times the product
over the subtype `{i // i ∉ s}` (`Finset.prod_mul_prod_subtype_notMem`). This is the form of
`Finset.prod_mul_prod_compl` in which the complement is a type, as it is when a family is
restricted to the indices outside `s`. The additive form is `Finset.sum_add_sum_subtype_notMem`.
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

end Finset
