/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Set.Insert

/-!
# Sum-free sets

This file defines `Set.IsSumFree` for a type with addition, using the convention of
Green–Ruzsa, *Sum-free sets in abelian groups*, §1: the sum of two elements of the set must
lie outside it, even when the elements coincide.

`Set.IsSumFree.add_notMem` applies this condition to two members, `Set.IsSumFree.mono`
restricts it to subsets, and `Set.IsSumFree.preimage` pulls it back along additive maps. The
empty set and singletons are handled by `Set.isSumFree_empty` and
`Set.isSumFree_singleton_iff`. Mathlib's bounded quantifier instances make the predicate
decidable on sets coerced from finsets.
-/

public section

namespace Set

variable {G : Type*} [Add G] {s t : Set G} {x y : G}

/-- A set `s` is sum-free if `x + y ∉ s` whenever `x, y ∈ s`, including when `x = y`. -/
def IsSumFree (s : Set G) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x + y ∉ s

/-- A set `s` is sum-free exactly when every sum of two members lies outside `s`.
This is not a simp lemma: simplification should preserve `IsSumFree` on arbitrary sets
and use the specialized rules for the empty set and singletons. -/
theorem isSumFree_iff : IsSumFree s ↔ ∀ x ∈ s, ∀ y ∈ s, x + y ∉ s :=
  Iff.rfl

/-- Sum-freeness of a finset viewed as a set is decidable by checking all pairs. -/
instance IsSumFree.instDecidable [DecidableEq G] {A : Finset G} :
    Decidable (IsSumFree (A : Set G)) :=
  decidable_of_iff (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) isSumFree_iff.symm

/-- The sum of two members of a sum-free set is not a member of that set. -/
theorem IsSumFree.add_notMem (hs : IsSumFree s) (hx : x ∈ s) (hy : y ∈ s) : x + y ∉ s :=
  hs hx hy

/-- A subset of a sum-free set is sum-free. -/
theorem IsSumFree.mono (hs : IsSumFree s) (ht : t ⊆ s) : IsSumFree t :=
  fun _ hx _ hy hxy ↦ hs.add_notMem (ht hx) (ht hy) (ht hxy)

/-- The preimage of a sum-free set under an additive map is sum-free. -/
theorem IsSumFree.preimage {H F : Type*} [Add H] [FunLike F G H] [AddHomClass F G H]
    {s : Set H} (hs : s.IsSumFree) (f : F) : (f ⁻¹' s).IsSumFree :=
  isSumFree_iff.mpr fun _ hx _ hy hxy ↦
    hs.add_notMem hx hy (by rwa [mem_preimage, map_add] at hxy)

/-- The empty set is sum-free (`IsSumFree`). -/
@[simp] theorem isSumFree_empty : IsSumFree (∅ : Set G) :=
  isSumFree_iff.mpr fun x hx ↦ (notMem_empty x hx).elim

/-- The singleton `{a}` is sum-free exactly when `a + a ≠ a`. -/
@[simp] theorem isSumFree_singleton_iff (a : G) : IsSumFree ({a} : Set G) ↔ a + a ≠ a := by
  simp only [isSumFree_iff, mem_singleton_iff, forall_eq]

end Set
