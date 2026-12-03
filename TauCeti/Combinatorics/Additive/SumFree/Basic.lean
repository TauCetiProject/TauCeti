/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Insert

/-!
# Sum-free finsets

This file defines `Finset.IsSumFree` for a type with addition, using the convention of
Green–Ruzsa, *Sum-free sets in abelian groups*, §1: the sum of two elements of the finset must
lie outside it, even when the elements coincide.

`Finset.isSumFree_iff` states the defining property, and `Finset.isSumFree_empty` and
`Finset.isSumFree_singleton_iff` handle the empty finset and singletons.
-/

public section

namespace Finset

variable {G : Type*} [Add G]

/-- A finset `A` is sum-free if `x + y ∉ A` whenever `x, y ∈ A`, including when `x = y`. -/
def IsSumFree (A : Finset G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A

/-- A finset `A` is sum-free exactly when every sum of two elements lies outside `A`.
This is not a simp lemma: simplification should preserve `IsSumFree` on arbitrary finsets
and use the specialized rules for the empty finset and singletons. -/
theorem isSumFree_iff {A : Finset G} : IsSumFree A ↔ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A :=
  Iff.rfl

/-- The empty finset is sum-free (`IsSumFree`). -/
@[simp] theorem isSumFree_empty : IsSumFree (∅ : Finset G) := by
  exact isSumFree_iff.mpr fun x hx => (notMem_empty x hx).elim

/-- The singleton `{a}` is sum-free exactly when `a + a ≠ a`. -/
@[simp] theorem isSumFree_singleton_iff (a : G) : IsSumFree ({a} : Finset G) ↔ a + a ≠ a := by
  simp only [isSumFree_iff, mem_singleton, forall_eq]

end Finset
