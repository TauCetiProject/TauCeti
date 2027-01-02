/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Homomorphisms with central range and actions on the center

A group homomorphism whose range lies in the center of its target has values that commute with
every element of the target. An action on a group by automorphisms restricts to an action on its
center, because the center is a characteristic subgroup. The conjugacy class of an element is
nontrivial exactly when the element is not central. A subgroup of order at most two is centralized
by every element that normalizes it. An element that commutes with a maximal subgroup and with some
element outside it is central.

## Main definitions

* `MonoidHom.centerAction`: the action on the center induced by an action on a group.

## Main results

* `TauCeti.commute_of_range_le_center`: a value of a homomorphism with central range commutes with
  every element.
* `Subgroup.commute_of_mem_of_card_dvd_two`: an element `h` of a subgroup of order at most two
  commutes with `g` as soon as its conjugate by `g` is in the subgroup.
* `Subgroup.mem_center_of_isCoatom`: an element that commutes with every element of a maximal
  subgroup and with some element outside it is central.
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

namespace Subgroup

/-- **Subgroups of order at most two are central in their normalizer.** If `H` has order `1` or `2`
and the conjugate of `h ∈ H` by `g` is again in `H`, then `h` commutes with `g`. -/
theorem commute_of_mem_of_card_dvd_two {G : Type*} [Group G] {H : Subgroup G}
    (hH : Nat.card H ∣ 2) {g h : G} (hh : h ∈ H) (hconj : g * h * g⁻¹ ∈ H) : Commute h g := by
  rcases eq_or_ne h 1 with rfl | h1
  · exact Commute.one_left g
  -- Both `h` and its conjugate are the nontrivial element of `H`.
  have h2 := ((Nat.dvd_prime Nat.prime_two).mp hH).resolve_left fun hcard ↦
    h1 (mem_bot.mp (eq_bot_of_card_eq H hcard ▸ hh))
  have key := ((Nat.card_eq_two_iff' (1 : H)).mp h2).unique (y₁ := ⟨_, hconj⟩) (y₂ := ⟨h, hh⟩)
    (by simpa [Subtype.ext_iff] using h1) (by simpa [Subtype.ext_iff] using h1)
  exact (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val key)).symm

/-- An element that commutes with every element of a maximal subgroup `M`, and with some element
outside `M`, is central. By `Subgroup.isCoatom_of_index_prime`, this applies to subgroups of prime
index. -/
theorem mem_center_of_isCoatom {G : Type*} [Group G] {M : Subgroup G} (hM : IsCoatom M) {g t : G}
    (hg : ∀ m ∈ M, Commute m g) (ht : t ∉ M) (htg : Commute t g) : g ∈ center G := by
  have hle : M ≤ centralizer {g} := fun m hm ↦ mem_centralizer_singleton_iff.mpr (hg m hm)
  have htop := hM.lt_iff.mp (hle.lt_of_not_ge fun h ↦
    ht (h (mem_centralizer_singleton_iff.mpr htg)))
  exact centralizer_eq_top_iff_subset.mp htop rfl

end Subgroup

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
