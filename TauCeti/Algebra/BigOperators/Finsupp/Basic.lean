/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Products over finitely supported functions

This file evaluates the product over a finitely supported function to which a nonzero value has been
added at a point outside its support (`Finsupp.prod_add_single_of_notMem_support`). Unlike in
`Finsupp.prod_add_index`, nothing is assumed about the factors, not even that they are `1` at `0`.
-/

public section

namespace Finsupp

variable {α M N : Type*} [AddCommMonoid M] [CommMonoid N]

/-- Adding a nonzero value `b` at a point `a` outside the support of `f` multiplies the product over
`f` by the factor `h a b`. -/
@[to_additive /-- Adding a nonzero value `b` at a point `a` outside the support of `f` adds the
summand `h a b` to the sum over `f`. -/]
theorem prod_add_single_of_notMem_support {f : α →₀ M} {a : α} (ha : a ∉ f.support) {b : M}
    (hb : b ≠ 0) (h : α → M → N) : (f + single a b).prod h = h a b * f.prod h := by
  classical
  rw [prod_add_index_of_disjoint (by simpa [support_single a hb] using ha), mul_comm]
  congr 1
  simp [prod, support_single a hb]

end Finsupp
