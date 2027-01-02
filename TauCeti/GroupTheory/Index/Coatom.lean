/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Atoms
import TauCeti.GroupTheory.Index.Basic

/-!
# Maximal subgroups and the index

Every proper subgroup of finite index lies in a maximal subgroup. Finite index cannot be dropped:
the additive group `ℚ` has no maximal subgroup at all.

This is the algebraic input for maximal open subgroups of a topological group: a maximal subgroup
above an open subgroup is open.

A maximal subgroup `M` and a normal subgroup `C` that it does not contain generate the group, so
`M` has the same index in `C` as in the whole group.

## Main results

* `Subgroup.exists_isCoatom_le_of_finiteIndex`: a proper subgroup of finite index lies in a
  maximal subgroup, with additive form `AddSubgroup.exists_isCoatom_le_of_finiteIndex`.
* `Subgroup.relIndex_eq_index_of_isCoatom_of_not_le`: a maximal subgroup has the same index in a
  normal subgroup that it does not contain as in the whole group.
* `Subgroup.isCoatom_map_of_ker_le`: a surjective homomorphism maps a maximal subgroup containing
  its kernel to a maximal subgroup.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- **A proper subgroup of finite index lies in a maximal subgroup.** -/
@[to_additive /-- **A proper additive subgroup of finite index lies in a maximal additive
subgroup.** -/]
theorem exists_isCoatom_le_of_finiteIndex {K : Subgroup G} [K.FiniteIndex] (hK : K ≠ ⊤) :
    ∃ M : Subgroup G, IsCoatom M ∧ K ≤ M := by
  -- A proper subgroup above `K` of least index is maximal, because a strictly larger subgroup
  -- has strictly smaller index (Mathlib's `Subgroup.index_strictAnti`).
  obtain ⟨M, hM⟩ := exists_minimalFor_of_wellFoundedLT
    (fun M : Subgroup G ↦ K ≤ M ∧ M ≠ ⊤) index ⟨K, le_rfl, hK⟩
  have : M.FiniteIndex := finiteIndex_of_le hM.1.1
  refine ⟨M, ⟨hM.1.2, fun N hMN ↦ by_contra fun hN ↦ ?_⟩, hM.1.1⟩
  exact hM.not_lt ⟨hM.1.1.trans hMN.le, hN⟩ (index_strictAnti hMN)

/-- A maximal subgroup has the same index in a normal subgroup that it does not contain as in the
whole group. -/
@[to_additive /-- A maximal additive subgroup has the same index in a normal additive subgroup that
it does not contain as in the whole group. -/]
theorem relIndex_eq_index_of_isCoatom_of_not_le {M C : Subgroup G} (hM : IsCoatom M)
    [C.Normal] (hCM : ¬ C ≤ M) : M.relIndex C = M.index :=
  relIndex_eq_index_of_mul_eq_univ (by
    rw [← normal_mul, (hM.not_le_iff_codisjoint.mp hCM).symm.eq_top, coe_top])

/-- A surjective homomorphism maps a maximal subgroup containing its kernel to a maximal
subgroup. -/
@[to_additive /-- A surjective additive homomorphism maps a maximal additive subgroup containing its
kernel to a maximal additive subgroup. -/]
theorem isCoatom_map_of_ker_le {H : Type*} [Group H] {f : G →* H} (hf : Function.Surjective f)
    {M : Subgroup G} (hker : f.ker ≤ M) (hM : IsCoatom M) : IsCoatom (M.map f) := by
  have hcomap : (M.map f).comap f = M := comap_map_eq_self hker
  refine ⟨fun h ↦ hM.1 (by rw [← hcomap, h, comap_top]), fun L hL ↦ comap_injective hf ?_⟩
  have hlt := (comap_lt_comap_of_surjective hf).mpr hL
  rw [hcomap] at hlt
  rw [hM.2 _ hlt, comap_top]

end Subgroup
