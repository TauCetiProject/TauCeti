/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Homomorphisms with central range and actions on the center

A group homomorphism whose range lies in the center of its target has values that commute with
every element of the target. An action on a group by automorphisms restricts to an action on its
center, because the center is a characteristic subgroup. The conjugacy class of an element is
nontrivial exactly when the element is not central.

## Main definitions

* `MonoidHom.centerAction`: the action on the center induced by an action on a group.

## Main results

* `TauCeti.commute_of_range_le_center`: a value of a homomorphism with central range commutes with
  every element.
* `ConjClasses.mk_mem_noncenter_iff`: the class of `g` is noncentral exactly when `g` is not
  central.
* `MonoidHom.coe_centerAction_apply`: the action on the center is the restriction of the action.
* `MonoidHom.centerAction_comp`: it is compatible with restriction along a homomorphism.
-/

public section

namespace TauCeti

/-- A value of a homomorphism with central range commutes with every element. -/
theorem commute_of_range_le_center {F N B : Type*} [Group N] [Group B] [FunLike F N B]
    [MonoidHomClass F N B] (f : F) (hf : (f : N →* B).range ≤ Subgroup.center B) (n : N)
    (x : B) : Commute (f n) x :=
  (hf ⟨n, rfl⟩).comm x

end TauCeti

namespace ConjClasses

/-- The conjugacy class of `g` is noncentral exactly when `g` is not in the center. -/
theorem mk_mem_noncenter_iff {G : Type*} [Group G] {g : G} :
    ConjClasses.mk g ∈ noncenter G ↔ g ∉ Subgroup.center G := by
  have hbij := mk_bijOn G
  refine iff_not_comm.1 ⟨fun h ↦ hbij.mapsTo h, fun h ↦ ?_⟩
  obtain ⟨z, hz, hzg⟩ := hbij.surjOn h
  exact (mk_eq_mk_iff_isConj.1 hzg).eq_of_left_mem_center hz ▸ hz

end ConjClasses

namespace MonoidHom

variable {Γ H : Type*} [Monoid Γ] [Group H]

/-- The action on the center induced by an action on a group. -/
def centerAction (α : Γ →* MulAut H) : Γ →* MulAut (Subgroup.center H) :=
  (MulAut.characteristic (Subgroup.center H)).comp α

/-- The action on the center is the restriction of the action on the group. -/
@[simp]
theorem coe_centerAction_apply (α : Γ →* MulAut H) (γ : Γ) (z : Subgroup.center H) :
    (α.centerAction γ z : H) = α γ z := by
  rw [centerAction, comp_apply, MulAut.characteristic_apply_apply_coe]

/-- The action on the center is compatible with restriction along a homomorphism. -/
theorem centerAction_comp {Δ : Type*} [Monoid Δ] (α : Γ →* MulAut H) (f : Δ →* Γ) :
    (α.comp f).centerAction = α.centerAction.comp f := by
  rw [centerAction, centerAction, comp_assoc]

end MonoidHom
