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
def IsAGroup (G : Type*) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → ∀ P : Sylow p G, IsMulCommutative P

/-- The defining condition for a group to be an A-group. -/
theorem isAGroup_def {G : Type*} [Group G] :
    IsAGroup G ↔ ∀ p : ℕ, p.Prime → ∀ P : Sylow p G, IsMulCommutative P :=
  Iff.rfl

namespace IsAGroup

variable {G : Type*} [Group G]

/-- Every abelian group is an A-group. -/
theorem of_isMulCommutative [IsMulCommutative G] : IsAGroup G :=
  fun _ _ _ ↦ inferInstance

/-- A group admitting an injective homomorphism into an A-group is an A-group. -/
theorem of_injective {H : Type*} [Group H] {f : H →* G} (hG : IsAGroup G)
    (hf : Function.Injective f) : IsAGroup H := by
  intro p hp P
  obtain ⟨Q, hQ⟩ := P.exists_comap_eq_of_injective hf
  let : IsMulCommutative Q := hG p hp Q
  -- A Sylow subgroup and its underlying subgroup have definitionally equal carriers.
  -- Expose the underlying subgroup so that the equality of subgroups `hQ` can rewrite it.
  change IsMulCommutative ↥(P : Subgroup H)
  rw [← hQ]
  exact (Q : Subgroup G).comap_injective_isMulCommutative hf

/-- Every subgroup of an A-group is an A-group. -/
theorem subgroup (hG : IsAGroup G) (H : Subgroup G) : IsAGroup H :=
  hG.of_injective H.subtype_injective

end IsAGroup

end TauCeti
