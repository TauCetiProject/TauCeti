/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The free group on one generator and cyclic subgroups

The homomorphism from the free group on one generator to a cyclic subgroup is surjective.
It is injective when the cyclic subgroup is infinite.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- The homomorphism from the free group on one generator sending that generator to `q`. -/
noncomputable def zpowersFreeGroupHom (q : G) : FreeGroup Unit →* Subgroup.zpowers q :=
  FreeGroup.lift fun _ ↦ ⟨q, Subgroup.mem_zpowers q⟩

/-- The free generator maps to the generator of the cyclic subgroup. -/
@[simp] theorem zpowersFreeGroupHom_of (q : G) (i : Unit) :
    zpowersFreeGroupHom q (FreeGroup.of i) = ⟨q, Subgroup.mem_zpowers q⟩ :=
  FreeGroup.lift_apply_of

/-- The image of the free generator generates the target. -/
theorem zpowersFreeGroupHom_surjective (q : G) : Function.Surjective (zpowersFreeGroupHom q) := by
  intro g
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
  exact ⟨FreeGroup.of () ^ k, Subtype.ext (by simp [zpowersFreeGroupHom, hk])⟩

/-- The generator homomorphism is injective when `q` has infinite order. -/
theorem zpowersFreeGroupHom_injective {q : G} (hq : ¬ IsOfFinOrder q) :
    Function.Injective (zpowersFreeGroupHom q) := by
  intro a b hab
  obtain ⟨i, rfl⟩ := FreeGroup.freeGroupUnitEquivInt.symm.surjective a
  obtain ⟨j, rfl⟩ := FreeGroup.freeGroupUnitEquivInt.symm.surjective b
  apply congrArg FreeGroup.freeGroupUnitEquivInt.symm
  apply injective_zpow_iff_not_isOfFinOrder.mpr hq
  -- The inverse free-group equivalence sends an integer to that power of the generator.
  change zpowersFreeGroupHom q (FreeGroup.of () ^ i) =
    zpowersFreeGroupHom q (FreeGroup.of () ^ j) at hab
  simpa [zpowersFreeGroupHom] using congrArg Subtype.val hab

end Subgroup
