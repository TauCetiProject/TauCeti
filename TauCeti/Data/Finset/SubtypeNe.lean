/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Subsets with and without a given element

The finite sets of `α` split into those avoiding a given element `a` and those containing it.
Both kinds are indexed by the finite sets `S` of the other elements `{b // b ≠ a}`: the first by
`S` itself, read in `α`, and the second by `S` with `a` inserted. This splits a cube indexed by
`Finset α` into its two faces in the direction of `a`.

## Main definitions

* `Finset.subtypeNeSumEquiv a`: the equivalence `Finset {b // b ≠ a} ⊕ Finset {b // b ≠ a} ≃
  Finset α` sending `S` on the left to `S.map (Function.Embedding.subtype _)` and `S` on the right
  to `insert a (S.map (Function.Embedding.subtype _))`.

## Main results

* `Finset.insert_map_subtype_subset_insert_map_subtype_iff`,
  `Finset.map_subtype_subset_insert_map_subtype_iff`,
  `Finset.not_insert_map_subtype_subset_map_subtype`: inclusions between the two kinds of sets.
* `Fintype.prod_finset_eq_prod_map_subtype_mul_prod_insert`: a product over all finite sets of `α`
  is the product over the sets avoiding `a` times the product over the sets containing `a`.
-/

public section

open Function

namespace Finset

variable {α : Type*} [DecidableEq α] (a : α)

omit [DecidableEq α] in
/-- The element `a` does not lie in a finite set of the other elements, read in `α`. -/
theorem notMem_map_subtype_ne (S : Finset {b // b ≠ a}) : a ∉ S.map (Embedding.subtype _) := by
  simp

variable {a}

/-- Inserting `a` reflects inclusion of finite sets of the other elements. -/
theorem insert_map_subtype_subset_insert_map_subtype_iff {S T : Finset {b // b ≠ a}} :
    insert a (S.map (Embedding.subtype _)) ⊆ insert a (T.map (Embedding.subtype _)) ↔ S ⊆ T := by
  rw [insert_subset_insert_iff (notMem_map_subtype_ne a S), map_subset_map]

/-- A finite set of the other elements lies in `T` with `a` inserted exactly when it lies in
`T`. -/
@[simp]
theorem map_subtype_subset_insert_map_subtype_iff {S T : Finset {b // b ≠ a}} :
    S.map (Embedding.subtype _) ⊆ insert a (T.map (Embedding.subtype _)) ↔ S ⊆ T := by
  rw [subset_insert_iff_of_notMem (notMem_map_subtype_ne a S), map_subset_map]

/-- A finite set containing `a` never lies in a finite set of the other elements. -/
@[simp]
theorem not_insert_map_subtype_subset_map_subtype {S T : Finset {b // b ≠ a}} :
    ¬insert a (S.map (Embedding.subtype _)) ⊆ T.map (Embedding.subtype _) :=
  fun h ↦ notMem_map_subtype_ne a T (h (mem_insert_self a _))

variable (a)

/-- **Finite sets with and without `a`.** The finite sets of `α` are the finite sets `S` of the
other elements, read in `α`, together with these sets with `a` inserted. -/
-- The body is exposed so that a family of types indexed by `Finset α`, evaluated at
-- `subtypeNeSumEquiv a (.inl S)` or `subtypeNeSumEquiv a (.inr S)`, unfolds to the family at the
-- set itself, as reindexing products of such families requires.
@[expose]
def subtypeNeSumEquiv : Finset {b // b ≠ a} ⊕ Finset {b // b ≠ a} ≃ Finset α where
  toFun := Sum.elim (fun S ↦ S.map (Embedding.subtype _))
    fun S ↦ insert a (S.map (Embedding.subtype _))
  invFun T := if a ∈ T then .inr (T.subtype (· ≠ a)) else .inl (T.subtype (· ≠ a))
  left_inv := by
    rintro (S | S) <;> simp only [Sum.elim_inl, Sum.elim_inr, notMem_map_subtype_ne,
      mem_insert_self, ite_true, ite_false, Sum.inl.injEq, Sum.inr.injEq] <;>
      ext ⟨b, hb⟩ <;> simp [hb]
  right_inv T := by
    have hT : (T.subtype (· ≠ a)).map (Embedding.subtype _) = T.erase a := by
      rw [subtype_map, filter_ne']
    by_cases ha : a ∈ T <;> simp [ha, hT, erase_eq_of_notMem]

@[simp]
theorem subtypeNeSumEquiv_inl (S : Finset {b // b ≠ a}) :
    subtypeNeSumEquiv a (.inl S) = S.map (Embedding.subtype _) :=
  (rfl)

@[simp]
theorem subtypeNeSumEquiv_inr (S : Finset {b // b ≠ a}) :
    subtypeNeSumEquiv a (.inr S) = insert a (S.map (Embedding.subtype _)) :=
  (rfl)

/-- The inverse of `Finset.subtypeNeSumEquiv a` sends `T` to its elements other than `a`, on the
right if `a ∈ T` and on the left otherwise. -/
theorem subtypeNeSumEquiv_symm_apply (T : Finset α) :
    (subtypeNeSumEquiv a).symm T =
      if a ∈ T then .inr (T.subtype (· ≠ a)) else .inl (T.subtype (· ≠ a)) :=
  (rfl)

end Finset

namespace Fintype

variable {α M : Type*} [DecidableEq α] [Fintype α] [CommMonoid M]

/-- A product over the finite sets of `α` is the product over the sets avoiding `a`, which are the
finite sets `S` of the other elements, times the product over the sets containing `a`, which are
these sets `S` with `a` inserted. -/
@[to_additive /-- A sum over the finite sets of `α` is the sum over the sets avoiding `a`, which
are the finite sets `S` of the other elements, plus the sum over the sets containing `a`, which are
these sets `S` with `a` inserted. -/]
theorem prod_finset_eq_prod_map_subtype_mul_prod_insert (a : α) (f : Finset α → M) :
    ∏ T, f T = (∏ S : Finset {b // b ≠ a}, f (S.map (Embedding.subtype _))) *
      ∏ S : Finset {b // b ≠ a}, f (insert a (S.map (Embedding.subtype _))) := by
  rw [← (Finset.subtypeNeSumEquiv a).prod_comp, prod_sum_type]
  simp

end Fintype
