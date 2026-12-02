/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Pi

/-!
# Relative indices in finite products

The relative index of two coordinatewise subgroups is the product of their relative indices.
The formula also covers infinite indices, with the convention that their natural-number index is
zero.
-/

public section

namespace Subgroup

/-- Relative indices of coordinatewise subgroups multiply over a finite product. -/
@[to_additive /-- Relative indices of coordinatewise additive subgroups multiply over a finite
product. -/]
theorem relIndex_pi_univ {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    (H K : ∀ i, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).relIndex (Subgroup.pi Set.univ K) = ∏ i, (H i).relIndex (K i) := by
  let e : (Subgroup.pi Set.univ K) ≃* (∀ i, K i) :=
    { toEquiv := (Equiv.subtypeEquivRight (by simp [Subgroup.mem_pi])).trans Equiv.subtypePiEquivPi
      map_mul' := fun _ _ ↦ rfl }
  have he : (Subgroup.pi Set.univ H).subgroupOf (Subgroup.pi Set.univ K) =
      (Subgroup.pi Set.univ fun i ↦ (H i).subgroupOf (K i)).comap e.toMonoidHom := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ,
      true_implies]
    rfl
  rw [Subgroup.relIndex, he, Subgroup.index_comap_of_surjective _ e.surjective,
    TauCeti.subgroup_index_pi_univ]
  rfl

end Subgroup
