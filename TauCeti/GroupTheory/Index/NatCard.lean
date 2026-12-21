/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.Index.Basic

/-!
# Relative indices as numbers of cosets

Let `J ≤ K` and `L` be subgroups of a group. The relative index `[K : L ∩ K]` is the number of left
cosets of `L ∩ K` in `K`. This file counts these cosets through the values of a function on `K`, and
compares them with the cosets of `L ∩ J` in `J`.

## Main results

* `Subgroup.relIndex_eq_natCard_of_surjective`: if the fibres of a surjection `f : K → T` are the
  left cosets of `L ∩ K`, then `[K : L ∩ K]` is the number of elements of `T`.
* `Subgroup.ncard_setOf_exists_inv_mul_out_mem`: `[J : L ∩ J]` of the left cosets of `L ∩ K` in `K`
  meet `J`.
* `Subgroup.relIndex_eq_relIndex_of_subset_mul`: if `K ⊆ J L`, all of them do, so
  `[K : L ∩ K] = [J : L ∩ J]`.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] {J K L : Subgroup G}

/-- **Counting cosets through a function.** If `f : K → T` is surjective and takes the same value at
`a` and `b` exactly when `a⁻¹ * b ∈ L`, then `[K : L ∩ K]` is the number of elements of `T`. -/
@[to_additive /-- If `f : K → T` is surjective and takes the same value at `a` and `b` exactly when
`-a + b ∈ L`, then `[K : L ∩ K]` is the number of elements of `T`. -/]
theorem relIndex_eq_natCard_of_surjective {T : Type*} {f : K → T} (hf : Function.Surjective f)
    (h : ∀ a b : K, f a = f b ↔ (a : G)⁻¹ * b ∈ L) : L.relIndex K = Nat.card T := by
  rw [relIndex, index_eq_card]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f fun a b hab ↦ ?_) ⟨?_, ?_⟩)
  · exact (h a b).2 (mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab))
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact QuotientGroup.eq.2 (mem_subgroupOf.2 ((h a b).1 hab))
  · exact fun t ↦ (hf t).elim fun a ha ↦ ⟨a, ha⟩

/-- **The cosets that meet a subgroup.** For `J ≤ K`, the number of left cosets of `L ∩ K` in `K`
that contain an element of `J` is `[J : L ∩ J]`. -/
@[to_additive /-- For `J ≤ K`, the number of cosets of `L ∩ K` in `K` that contain an element of `J`
is `[J : L ∩ J]`. -/]
theorem ncard_setOf_exists_inv_mul_out_mem (hJK : J ≤ K) :
    {q : K ⧸ L.subgroupOf K | ∃ b ∈ J, b⁻¹ * (q.out : G) ∈ L}.ncard = L.relIndex J := by
  rw [← relIndex_subgroupOf hJK, relIndex_eq_ncard_orbit]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨b, hb, hq⟩
    refine ⟨⟨⟨b, hJK hb⟩, mem_subgroupOf.2 hb⟩, ?_⟩
    rw [← QuotientGroup.out_eq' q]
    exact QuotientGroup.eq.2 (mem_subgroupOf.2 (by simpa using hq))
  · rintro ⟨b, rfl⟩
    refine ⟨b, mem_subgroupOf.1 b.property, ?_⟩
    have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (b • ((1 : K) : K ⧸ L.subgroupOf K))).symm
    simpa using mem_subgroupOf.1 h

/-- **The index in a factor.** If `J ≤ K` and `K ⊆ J L`, then `[K : L ∩ K] = [J : L ∩ J]`. -/
@[to_additive /-- If `J ≤ K` and `K ⊆ J + L`, then `[K : L ∩ K] = [J : L ∩ J]`. -/]
theorem relIndex_eq_relIndex_of_subset_mul (hJK : J ≤ K) (h : (K : Set G) ⊆ (J : Set G) * L) :
    L.relIndex K = L.relIndex J := by
  have hmul : (J.subgroupOf K : Set K) * (L.subgroupOf K : Set K) = Set.univ := by
    refine Set.eq_univ_of_forall fun k ↦ ?_
    obtain ⟨b, hb, c, hc, hbc⟩ := h k.property
    exact ⟨⟨b, hJK hb⟩, mem_subgroupOf.2 hb, ⟨b, hJK hb⟩⁻¹ * k,
      mem_subgroupOf.2 (by simpa [← hbc] using hc), mul_inv_cancel_left _ _⟩
  rw [← relIndex_subgroupOf hJK, relIndex_eq_index_of_mul_eq_univ hmul, relIndex]

end Subgroup
