/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow

/-!
# A-groups

An A-group is a group whose Sylow subgroups are all abelian. Abelian groups are A-groups,
and subgroups of A-groups inherit this property. These statements also hold for infinite
ambient groups, with Sylow subgroups understood as maximal `p`-subgroups.
-/

public section

namespace TauCeti

/-- A group is an A-group if its Sylow `p`-subgroups are abelian for every prime `p`. -/
@[expose] def IsAGroup (G : Type*) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → ∀ P : Sylow p G, IsMulCommutative P

namespace IsAGroup

variable {G : Type*} [Group G]

/-- Every abelian group is an A-group. -/
theorem of_isMulCommutative [IsMulCommutative G] : IsAGroup G :=
  fun _ _ _ ↦ inferInstance

/-- Every subgroup of an A-group is an A-group. -/
theorem subgroup (hG : IsAGroup G) (H : Subgroup G) : IsAGroup H := by
  intro p hp P
  obtain ⟨Q, hQ⟩ := P.exists_comap_subtype_eq
  let : IsMulCommutative Q := hG p hp Q
  change IsMulCommutative ↥(P : Subgroup H)
  rw [← hQ]
  exact (Q : Subgroup G).comap_injective_isMulCommutative H.subtype_injective

end IsAGroup

end TauCeti
