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
class IsAGroup (G : Type*) [Group G] : Prop where
  /-- Sylow subgroups for a prime `p` are commutative. -/
  isMulCommutative_sylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsMulCommutative P

/-- The defining condition for a group to be an A-group. -/
theorem isAGroup_def {G : Type*} [Group G] :
    IsAGroup G ↔ ∀ p : ℕ, p.Prime → ∀ P : Sylow p G, IsMulCommutative P := by
  constructor
  · intro h p hp P
    let : Fact p.Prime := ⟨hp⟩
    exact h.isMulCommutative_sylow p P
  · intro h
    exact ⟨fun p _ P ↦ h p Fact.out P⟩

namespace IsAGroup

variable {G : Type*} [Group G]

/-- Every abelian group is an A-group. -/
instance (priority := low) of_isMulCommutative [IsMulCommutative G] : IsAGroup G :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- Sylow subgroups of an A-group are commutative. -/
instance sylow_isMulCommutative [IsAGroup G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    IsMulCommutative P :=
  IsAGroup.isMulCommutative_sylow p P

/-- A group admitting an injective homomorphism into an A-group is an A-group. -/
theorem of_injective {H : Type*} [Group H] {f : H →* G} [IsAGroup G]
    (hf : Function.Injective f) : IsAGroup H := by
  refine ⟨?_⟩
  intro p hp P
  obtain ⟨Q, hQ⟩ := P.exists_comap_eq_of_injective hf
  let : IsMulCommutative Q := inferInstance
  -- A Sylow subgroup and its underlying subgroup have definitionally equal carriers.
  -- Expose the underlying subgroup so that the equality of subgroups `hQ` can rewrite it.
  change IsMulCommutative ↥(P : Subgroup H)
  rw [← hQ]
  exact (Q : Subgroup G).comap_injective_isMulCommutative hf

/-- Every subgroup of an A-group is an A-group. -/
instance subgroup [IsAGroup G] (H : Subgroup G) : IsAGroup H :=
  of_injective H.subtype_injective

end IsAGroup

/-- Every `p`-subgroup of an A-group is commutative when `p` is prime. -/
theorem _root_.IsPGroup.isMulCommutative_of_isAGroup {G : Type*} [Group G] [IsAGroup G]
    {p : ℕ} [Fact p.Prime] {P : Subgroup G} (hP : IsPGroup p P) : IsMulCommutative P := by
  obtain ⟨Q, hQ⟩ := hP.exists_le_sylow
  exact .of_setLike_mul_comm fun _ ha _ hb ↦ setLike_mul_comm (hQ ha) (hQ hb)

end TauCeti
