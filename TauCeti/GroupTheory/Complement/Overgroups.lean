/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.Algebra.Group.Subgroup.ModularLaw
public import TauCeti.Algebra.Group.Subgroup.Normalizer

/-!
# Subgroups containing a complement of a normal subgroup

Let `N` be a normal subgroup of a group `G` and `D` a complement of `N`, so that every element of
`G` is a unique product `n * d` with `n ∈ N` and `d ∈ D`. A subgroup `L` of `G` containing `D` is
determined by its intersection with `N`: by Dedekind's modular law `L = (L ⊓ N) ⊔ D`. The
intersection is a subgroup of `N` normalized by `D`, and every subgroup `M` of `N` normalized by `D`
arises, from `L = M ⊔ D`. The subgroups of `G` containing `D` therefore correspond to the subgroups
of `N` that are invariant under conjugation by `D`, and the correspondence preserves inclusion.

For a group acting on a set with a regular normal subgroup `N`, the stabilizer of a point is a
complement of `N`, and the subgroups containing a point stabilizer are the stabilizers of the
blocks through that point; this is how the correspondence is applied.

## Main definitions

* `Subgroup.IsComplement'.invariantSubgroupOrderIsoIci`: the order isomorphism from the subgroups
  of `N` closed under conjugation by the elements of `D` to the subgroups of `G` containing `D`.

## Main results

* `Subgroup.IsComplement'.coe_invariantSubgroupOrderIsoIci_apply`,
  `Subgroup.IsComplement'.coe_invariantSubgroupOrderIsoIci_symm_apply`: the correspondence sends
  `M` to `M ⊔ D`, and its inverse sends `L` to `L ⊓ N`, as a subgroup of `N`.

The two halves of the bijection are `Subgroup.map_subtype_sup_subgroupOf_of_disjoint` and
`Subgroup.subgroupOf_map_subtype_sup_of_mul_eq_univ`, and the condition on `M` is the pointwise form
of `D ≤ normalizer M` given by `Subgroup.le_normalizer_map_subtype_iff`.

The two halves have additive versions. The correspondence itself is stated with
`MulAut.conjNormal`, which has no additive counterpart in Mathlib, and has none.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7, for the subgroups of a regular normal subgroup invariant under a
  point stabilizer.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

namespace Subgroup

namespace IsComplement'

variable {G : Type*} [Group G] {N D : Subgroup G} [N.Normal]

/-- For a normal subgroup `N` of `G` with a complement `D`, the subgroups of `N` closed under
conjugation by the elements of `D` correspond to the subgroups of `G` containing `D`: a subgroup
`M` of `N` goes to `M ⊔ D`, and a subgroup `L` containing `D` goes back to `L ⊓ N`. -/
def invariantSubgroupOrderIsoIci (h : N.IsComplement' D) :
    {M : Subgroup N // ∀ g ∈ D, ∀ m ∈ M, MulAut.conjNormal g m ∈ M} ≃o Set.Ici D :=
  Equiv.toOrderIso
    { toFun M := ⟨M.val.map N.subtype ⊔ D, Set.mem_Ici.mpr le_sup_right⟩
      invFun L := ⟨L.val.subgroupOf N, fun g hg m hm ↦ mem_subgroupOf.mpr <| by
        rw [MulAut.conjNormal_apply]
        exact mul_mem (mul_mem (L.property hg) (mem_subgroupOf.mp hm)) (inv_mem (L.property hg))⟩
      left_inv M := Subtype.ext <| map_subtype_sup_subgroupOf_of_disjoint h.disjoint
        (le_normalizer_map_subtype_iff.mpr M.property)
      right_inv L := Subtype.ext (subgroupOf_map_subtype_sup_of_mul_eq_univ h.mul_eq L.property) }
    (fun _ _ hM ↦ Subtype.mk_le_mk.mpr (sup_le_sup_right (map_mono (Subtype.coe_le_coe.mpr hM)) D))
    (fun _ _ hL ↦ Subtype.mk_le_mk.mpr (subgroupOf_mono N (Subtype.coe_le_coe.mpr hL)))

/-- The correspondence sends a subgroup `M` of `N` closed under conjugation by the elements of the
complement `D` to `M ⊔ D`. -/
@[simp]
theorem coe_invariantSubgroupOrderIsoIci_apply (h : N.IsComplement' D)
    (M : {M : Subgroup N // ∀ g ∈ D, ∀ m ∈ M, MulAut.conjNormal g m ∈ M}) :
    (h.invariantSubgroupOrderIsoIci M : Subgroup G) = M.val.map N.subtype ⊔ D :=
  (rfl)

/-- The inverse correspondence sends a subgroup `L` containing the complement `D` to `L ⊓ N`,
as a subgroup of `N`. -/
@[simp]
theorem coe_invariantSubgroupOrderIsoIci_symm_apply (h : N.IsComplement' D) (L : Set.Ici D) :
    (h.invariantSubgroupOrderIsoIci.symm L : Subgroup N) = L.val.subgroupOf N :=
  (rfl)

end IsComplement'

end Subgroup
