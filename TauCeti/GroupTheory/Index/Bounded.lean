/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.Algebra.GroupAction.PermutationRepresentation
import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.Index.Basic

/-!
# Subgroups of bounded index

A finitely generated group has only finitely many subgroups of any given finite index
(`Subgroup.finite_setOf_index_eq`), hence only finitely many whose index lies in a given finite
set of positive integers, such as those of index at most `n` (`Subgroup.finite_setOf_index_mem`).
A subgroup `H` of index `n ≠ 0` is the stabilizer of the coset `H` for the action of `G` on the
`n` cosets of `H`, so it is the preimage of a point stabilizer of `Equiv.Perm (Fin n)` under a
homomorphism `G →* Equiv.Perm (Fin n)`; a finitely generated group has only finitely many such
homomorphisms (`IsMulFG.finite_monoidHom`). In any group, only finitely many subgroups
contain a given subgroup of finite index (`Subgroup.finite_Ici`).

The second half bounds the index of a normal core read through a homomorphism. If `H ≤ K` has
finite index `d`, its normal core `C` is the kernel of the action of `K` on the `d` cosets of `H`,
so `[K : C]` divides `d!` (Mathlib's `Subgroup.index_normalCore_dvd_factorial_index`); since
`[K : C] = [H : C] · d`, the relative index `[H : C]` divides `(d - 1)!`
(`Subgroup.relIndex_normalCore_dvd_factorial_index_sub_one`). The same bound holds for the preimage
of `C` under any homomorphism `f : G →* K` with range in `H`
(`Subgroup.index_comap_normalCore_dvd_factorial_index_sub_one`); this preimage is the kernel of
the action of `G` on the cosets of `H` through `f`.

Together these say that when a finitely generated group `G` maps into overgroups in which its image
has index at most `D`, the preimages of the normal cores of the images are normal subgroups of `G`
of index at most `(D - 1)!`, and only finitely many normal subgroups of `G` arise this way. For a
surface group and its discrete overgroups of bounded index, these are the finitely many normal
subgroups whose regular finite covers carry the overgroups' extra symmetries.

## Main results

* `Subgroup.encard_Ici_le_two_pow_index`: at most `2 ^ n` overgroups for finite index `n`.
* `Subgroup.finite_Ici`: only finitely many subgroups contain a given subgroup of finite index.
* `Subgroup.finite_setOf_index_eq`: a finitely generated group has finitely many subgroups of each
  index `n ≠ 0`.
* `Subgroup.finite_setOf_index_mem`: a finitely generated group has finitely many subgroups whose
  index lies in a finite set not containing `0`.
* `Subgroup.relIndex_normalCore_dvd_factorial_index_sub_one`: a subgroup of finite index `d` has
  relative index dividing `(d - 1)!` over its normal core.
* `Subgroup.index_comap_normalCore_dvd_factorial_index_sub_one`: if `f : G →* K` has range in a
  subgroup `H` of finite index `d`, the preimage of the normal core of `H` has index dividing
  `(d - 1)!`.

## References

* M. Hall, Jr., *Subgroups of finite index in free groups*, Canad. J. Math. 1 (1949), 187–190
  (finiteness of the number of subgroups of a given finite index in a finitely generated group).
-/

public section

open Nat

namespace Subgroup

/-- A subgroup of finite index `n` has at most `2 ^ n` overgroups.
Each is determined by the left cosets it contains, even without normality. -/
@[to_additive AddSubgroup.encard_Ici_le_two_pow_index
  /-- An additive subgroup of finite index `n` has at most `2 ^ n`
overgroups, each determined by the cosets it contains. -/]
theorem encard_Ici_le_two_pow_index {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] :
    (Set.Ici H).encard ≤ ↑(2 ^ H.index : ℕ) := by
  classical
  -- Each overgroup corresponds to a block containing the identity coset.
  have key := ENat.card_le_card_of_injective (Subtype.val_injective.comp
    (MulAction.block_stabilizerOrderIso G ((1 : G) : G ⧸ H)).symm.injective)
  rw [MulAction.stabilizer_quotient] at key
  let := Fintype.ofFinite (G ⧸ H)
  rw [← ENat.card_coe_set_eq]
  refine key.trans_eq ?_
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_set, index_eq_card, Nat.card_eq_fintype_card]

/-- Only finitely many subgroups contain a given subgroup of finite index. -/
@[to_additive /-- Only finitely many additive subgroups contain a given additive subgroup of finite
index. -/]
theorem finite_Ici {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    (Set.Ici H).Finite :=
  Set.finite_of_encard_le_coe H.encard_Ici_le_two_pow_index

section Finiteness

variable {G : Type*} [Group G] [Group.FG G]

/-- **Finitely many subgroups of a given index.** A finitely generated group has only finitely many
subgroups of index `n`, for every `n ≠ 0`. For `n = 0`, the subgroups of infinite index, the
statement fails already for `ℤ²`, whose subgroups `ℤ ∙ (1, k)` have infinite index and are pairwise
distinct. -/
theorem finite_setOf_index_eq {n : ℕ} (hn : n ≠ 0) : {H : Subgroup G | H.index = n}.Finite := by
  refine (Set.finite_range fun p : (G →* Equiv.Perm (Fin n)) × Fin n =>
    (MulAction.stabilizer (Equiv.Perm (Fin n)) p.2).comap p.1).subset ?_
  rintro H (hH : H.index = n)
  have : H.FiniteIndex := ⟨hH ▸ hn⟩
  -- Enumerate the `n` cosets of `H` and read the action of `G` on them as permutations.
  let e : G ⧸ H ≃ Fin n := Finite.equivFinOfCardEq hH
  exact ⟨(Equiv.permutationRepresentation e, e ((1 : G) : G ⧸ H)),
    (Equiv.comap_stabilizer_permutationRepresentation e _).trans (MulAction.stabilizer_quotient H)⟩

/-- **Finitely many subgroups of bounded index.** A finitely generated group has only finitely many
subgroups whose index lies in a finite set `s` of natural numbers not containing `0`; for instance
`s = Set.Icc 1 n`, the subgroups of finite index at most `n`. -/
theorem finite_setOf_index_mem {s : Set ℕ} (hs : s.Finite) (hs₀ : 0 ∉ s) :
    {H : Subgroup G | H.index ∈ s}.Finite := by
  refine (hs.biUnion fun k hk => finite_setOf_index_eq (ne_of_mem_of_not_mem hk hs₀)).subset ?_
  intro H hH
  exact Set.mem_biUnion hH rfl

end Finiteness

section NormalCore

variable {G K : Type*} [Group G] [Group K]

/-- **The normal core has index dividing `(d - 1)!` in a subgroup of index `d`.** For a subgroup
`H` of finite index `d`, the relative index `[H : C]` of its normal core `C` divides `(d - 1)!`.
This sharpens Mathlib's `Subgroup.index_normalCore_dvd_factorial_index`, `[K : C] ∣ d!`. -/
theorem relIndex_normalCore_dvd_factorial_index_sub_one (H : Subgroup K) [H.FiniteIndex] :
    H.normalCore.relIndex H ∣ (H.index - 1)! := by
  have hd : H.index ≠ 0 := FiniteIndex.index_ne_zero
  have h := H.index_normalCore_dvd_factorial_index
  rw [← relIndex_mul_index H.normalCore_le, ← mul_factorial_pred hd, mul_comm H.index] at h
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hd) h

/-- **The preimage of a normal core of bounded index.** If the range of `f : G →* K` lies in a
subgroup `H` of finite index `d`, then the preimage under `f` of the normal core of `H` is a normal
subgroup of `G` of index dividing `(d - 1)!`. -/
theorem index_comap_normalCore_dvd_factorial_index_sub_one (H : Subgroup K) [H.FiniteIndex]
    {f : G →* K} (hf : f.range ≤ H) :
    (H.normalCore.comap f).index ∣ (H.index - 1)! := by
  rw [index_comap]
  exact (relIndex_dvd_of_le_right hf).trans H.relIndex_normalCore_dvd_factorial_index_sub_one

end NormalCore

end Subgroup
