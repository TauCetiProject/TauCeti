/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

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

/-- The partition of `insert a s` obtained from a partition `P` of a subset `u ⊆ s` by adding the
block `insert a (s \ u)`. -/
private def extendInsert (ha : a ∉ s) (hu : u ⊆ s) (P : Finpartition u) :
    Finpartition (insert a s) :=
  P.extend (b := insert a (s \ u)) (insert_nonempty _ _).ne_empty
    (disjoint_insert_right.mpr ⟨fun h ↦ ha (hu h), disjoint_sdiff⟩)
    (by
      ext x
      simp only [mem_union, mem_insert, mem_sdiff]
      constructor
      · rintro (h | rfl | ⟨h, -⟩)
        · exact Or.inr (hu h)
        · exact Or.inl rfl
        · exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inr (Or.inl rfl)
        · by_cases hxu : x ∈ u
          · exact Or.inl hxu
          · exact Or.inr (Or.inr ⟨h, hxu⟩))

/-- The blocks of `extendInsert ha hu P` are the blocks of `P` and `insert a (s \ u)`. -/
private theorem parts_extendInsert (ha : a ∉ s) (hu : u ⊆ s) (P : Finpartition u) :
    (extendInsert ha hu P).parts = insert (insert a (s \ u)) P.parts := by
  rw [extendInsert, extend_parts]

/-- For `a ∉ s` and `u ⊆ s`, the block `insert a (s \ u)` is not a block of a partition of `u`. -/
theorem insert_sdiff_notMem_parts (ha : a ∉ s) (hu : u ⊆ s) (P : Finpartition u) :
    insert a (s \ u) ∉ P.parts :=
  fun h ↦ ha (hu (P.le h (mem_insert_self a _)))

/-- The block of a partition `Q` of `insert a s` that contains `a` is `insert a (s \ u)` for
`u = insert a s \ B`, and the other blocks form the partition `Q.avoid B` of `u`. -/
private theorem extendInsert_avoid_part (ha : a ∉ s) (Q : Finpartition (insert a s))
    (hu : insert a s \ Q.part a ⊆ s) :
    extendInsert ha hu (Q.avoid (Q.part a)) = Q := by
  set B := Q.part a
  have haB : a ∈ B := Q.mem_part_self.mpr (mem_insert_self a s)
  have hBQ : B ∈ Q.parts := Q.part_mem.mpr (mem_insert_self a s)
  have hBs : B ⊆ insert a s := Q.le hBQ
  refine Finpartition.ext ?_
  rw [parts_extendInsert]
  have h1 : insert a (s \ (insert a s \ B)) = B := by
    ext x
    simp only [mem_insert, mem_sdiff, not_and, not_not]
    constructor
    · rintro (rfl | ⟨hx, hxB⟩)
      · exact haB
      · exact hxB (Or.inr hx)
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr ⟨(mem_insert.mp (hBs hx)).resolve_left hxa, fun _ ↦ hx⟩
  have h2 : (Q.avoid B).parts = Q.parts.erase B := by
    ext c
    rw [mem_avoid, mem_erase]
    constructor
    · rintro ⟨d, hd, hdB, rfl⟩
      have hdB' : d ≠ B := fun h ↦ hdB (h ▸ le_rfl)
      have hdisj : Disjoint d B := Q.disjoint hd hBQ hdB'
      rw [hdisj.sdiff_eq_left]
      exact ⟨hdB', hd⟩
    · rintro ⟨hcB, hc⟩
      have hdisj : Disjoint c B := Q.disjoint hc hBQ hcB
      exact ⟨c, hc, fun hle ↦ Q.ne_bot hc (hdisj.eq_bot_of_le hle), hdisj.sdiff_eq_left⟩
  rw [h1, h2, insert_erase hBQ]

/-- `extendInsert` is injective on pairs of a subset `u ⊆ s` and a partition of `u`. -/
private theorem extendInsert_inj (ha : a ∉ s) {u₁ u₂ : Finset α} (hu₁ : u₁ ⊆ s) (hu₂ : u₂ ⊆ s)
    {P₁ : Finpartition u₁} {P₂ : Finpartition u₂}
    (h : extendInsert ha hu₁ P₁ = extendInsert ha hu₂ P₂) :
    (⟨u₁, P₁⟩ : Σ u, Finpartition u) = ⟨u₂, P₂⟩ := by
  have hp := congrArg Finpartition.parts h
  simp only [parts_extendInsert] at hp
  have hb : insert a (s \ u₁) = insert a (s \ u₂) := by
    rcases mem_insert.mp (hp ▸ mem_insert_self _ _ : insert a (s \ u₁) ∈ _) with h' | h'
    · exact h'
    · exact absurd h' (fun h'' ↦ ha (hu₂ (P₂.le h'' (mem_insert_self a _))))
  have hsd : s \ u₁ = s \ u₂ := by
    simpa only [erase_insert (fun h ↦ ha (mem_sdiff.mp h).1)] using congrArg (erase · a) hb
  obtain rfl : u₁ = u₂ := by
    rw [← Finset.sdiff_sdiff_eq_self hu₁, ← Finset.sdiff_sdiff_eq_self hu₂, hsd]
  have hP : P₁.parts = P₂.parts := by
    simpa only [erase_insert (insert_sdiff_notMem_parts ha hu₁ _)] using
      congrArg (erase · (insert a (s \ u₁))) hp
  rw [Finpartition.ext hP]

/-- **Decomposition by the block of a new element.** For `a ∉ s` and every function `f` on sets
of blocks, the sum of `f Q.parts` over the partitions `Q` of `insert a s` is the sum, over the
subsets `u ⊆ s` and the partitions `P` of `u`, of `f` at the blocks of `P` together with the block
`insert a (s \ u)` containing `a`. -/
theorem sum_insert_eq_sum_powerset {M : Type*} [AddCommMonoid M] (ha : a ∉ s)
    (f : Finset (Finset α) → M) :
    ∑ Q : Finpartition (insert a s), f Q.parts =
      ∑ u ∈ s.powerset, ∑ P : Finpartition u, f (insert (insert a (s \ u)) P.parts) := by
  rw [← sum_sigma s.powerset (fun _ ↦ univ)
    (fun x : (Σ u : Finset α, Finpartition u) ↦ f (insert (insert a (s \ x.1)) x.2.parts))]
  symm
  refine sum_bij (fun x hx ↦ extendInsert ha (mem_powerset.mp (mem_sigma.mp hx).1) x.2)
    (fun _ _ ↦ mem_univ _) (fun x₁ h₁ x₂ h₂ h ↦ extendInsert_inj ha _ _ h) (fun Q _ ↦ ?_)
    (fun x hx ↦ by rw [parts_extendInsert])
  have hu : insert a s \ Q.part a ⊆ s := fun x hx ↦ by
    obtain ⟨hx, hxB⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp hx with rfl | hx
    · exact absurd (Q.mem_part_self.mpr (mem_insert_self _ s)) hxB
    · exact hx
  exact ⟨⟨_, Q.avoid (Q.part a)⟩, mem_sigma.mpr ⟨mem_powerset.mpr hu, mem_univ _⟩,
    extendInsert_avoid_part ha Q hu⟩

end Finpartition
