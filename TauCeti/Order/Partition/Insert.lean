/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Order.Partition.MarkedPart

/-!
# Set partitions by the block of a new element

A partition `Q` of `insert a s`, for `a ∉ s`, is determined by the block of `Q` containing `a`,
which has the form `insert a (s \ u)` for a subset `u ⊆ s`, together with a partition of the
remaining elements `u`. This file records the resulting decomposition of sums over the partitions
of `insert a s`. It is the combinatorial content of recurrences that remove the block of one
element, such as `B_{n+1,k+1} = ∑ᵢ (n choose i) x_{i+1} B_{n-i,k}` for the partial Bell
polynomials.

## Main results

* `Finpartition.sum_insert_eq_sum_powerset`: for `a ∉ s` and any function `f` of the set of
  blocks, `∑_Q f Q.parts = ∑_{u ⊆ s} ∑_{P ∈ Π(u)} f (insert (insert a (s \ u)) P.parts)`.

The decomposition is adapted from B. Braams, `lean-COMB`, `COMB/Bell/Finpartition.lean`
(<https://github.com/bjbraams/lean-COMB>).
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s u : Finset α} {a : α}

/-- For `a ∉ s` and `u ⊆ s`, the block `insert a (s \ u)` is not a block of a partition of `u`. -/
theorem insert_sdiff_notMem_parts (ha : a ∉ s) (hu : u ⊆ s) (P : Finpartition u) :
    insert a (s \ u) ∉ P.parts :=
  fun h ↦ ha (hu (P.le h (mem_insert_self a _)))

/-- **Decomposition by the block of a new element.** For `a ∉ s` and every function `f` on sets
of blocks, the sum of `f Q.parts` over the partitions `Q` of `insert a s` is the sum, over the
subsets `u ⊆ s` and the partitions `P` of `u`, of `f` at the blocks of `P` together with the block
`insert a (s \ u)` containing `a`. -/
theorem sum_insert_eq_sum_powerset {M : Type*} [AddCommMonoid M] (ha : a ∉ s)
    (f : Finset (Finset α) → M) :
    ∑ Q : Finpartition (insert a s), f Q.parts =
      ∑ u ∈ s.powerset, ∑ P : Finpartition u, f (insert (insert a (s \ u)) P.parts) := by
  -- mark the block of `a`, the only block of `Q` that contains `a`
  have hmark (Q : Finpartition (insert a s)) : f Q.parts =
      ∑ B ∈ Q.parts, if a ∈ B then f (insert B (Q.parts.erase B)) else 0 := by
    have hQ : Q.part a ∈ Q.parts := Q.part_mem.mpr (mem_insert_self a s)
    have haQ : a ∈ Q.part a := Q.mem_part_self.mpr (mem_insert_self a s)
    rw [sum_eq_single_of_mem _ hQ fun B hB hne ↦
      ite_eq_right_iff.mpr fun haB ↦ absurd (Q.part_eq_of_mem hB haB).symm hne]
    simp only [haQ, ↓reduceIte, insert_erase hQ]
  have hite (B : Finset α) : (∑ T : Finpartition (insert a s \ B),
      if a ∈ B then f (insert B T.parts) else 0) =
      if a ∈ B then ∑ T : Finpartition (insert a s \ B), f (insert B T.parts) else 0 := by
    split_ifs <;> simp
  have hparts := Finset.sum_finpartition_sum_parts (insert a s)
    fun B T ↦ if a ∈ B then f (insert B T) else 0
  rw [sum_congr rfl fun Q _ ↦ hmark Q, hparts, sum_congr rfl fun B _ ↦ hite B, ← sum_filter,
    filter_filter]
  -- reindex the blocks `B ∋ a` by their complements `u = insert a s \ B ⊆ s`
  have hleft {u : Finset α} (hu : u ⊆ s) : insert a s \ insert a (s \ u) = u := by
    ext x
    have hxa : x ∈ u → x ≠ a := fun hx h ↦ ha (h ▸ hu hx)
    have := @hu x
    simp only [mem_sdiff, mem_insert, not_or, not_and, not_not]
    tauto
  have hright {B : Finset α} (hB : B ⊆ insert a s) (haB : a ∈ B) :
      insert a (s \ (insert a s \ B)) = B := by
    ext x
    have := @hB x
    simp only [mem_insert, mem_sdiff, not_and, not_not] at this ⊢
    by_cases hxa : x = a
    · subst hxa
      tauto
    · tauto
  refine sum_nbij' (fun B ↦ insert a s \ B) (fun u ↦ insert a (s \ u)) (fun B hB ↦ ?_)
    (fun u _ ↦ ?_) (fun B hB ↦ ?_) (fun u hu ↦ hleft (mem_powerset.mp hu)) (fun B hB ↦ ?_)
  · obtain ⟨-, -, haB⟩ := mem_filter.mp hB
    refine mem_powerset.mpr fun x hx ↦ ?_
    obtain ⟨hx, hxB⟩ := mem_sdiff.mp hx
    exact (mem_insert.mp hx).resolve_left fun h ↦ hxB (h ▸ haB)
  · exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_insert a sdiff_subset),
      insert_nonempty _ _, mem_insert_self _ _⟩
  · obtain ⟨hBs, -, haB⟩ := mem_filter.mp hB
    exact hright (mem_powerset.mp hBs) haB
  · obtain ⟨hBs, -, haB⟩ := mem_filter.mp hB
    rw [hright (mem_powerset.mp hBs) haB]

end Finpartition
