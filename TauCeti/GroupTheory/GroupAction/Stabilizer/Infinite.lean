/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Infinite stabilizers of a group action

This file defines the set of infinite point stabilizers of a group action. It is closed under
conjugation.

## Main definitions

* `TauCeti.infiniteStabilizers G X`: the infinite stabilizers of the points of `X`.

## Main results

* `MulEquiv.infiniteStabilizers_eq_image_map`: an equivariant bijection identifies the sets of
  infinite stabilizers.
* `TauCeti.conj_smul_mem_infiniteStabilizers_iff`: the set is closed under conjugation.
-/

public section

open MulAction Set
open scoped Pointwise

namespace TauCeti

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

/-- The set of infinite stabilizers of points of `X`. -/
def infiniteStabilizers (G X : Type*) [Group G] [MulAction G X] : Set (Subgroup G) :=
  {P | Infinite P ∧ ∃ x : X, stabilizer G x = P}

/-- Membership in the set of infinite stabilizers. -/
theorem mem_infiniteStabilizers_iff {P : Subgroup G} :
    P ∈ infiniteStabilizers G X ↔ Infinite P ∧ ∃ x : X, stabilizer G x = P := Iff.rfl

/-- The stabilizer of a point belongs to the set of infinite stabilizers when it is infinite. -/
@[simp]
theorem stabilizer_mem_infiniteStabilizers_iff {x : X} :
    stabilizer G x ∈ infiniteStabilizers G X ↔ Infinite (stabilizer G x) :=
  ⟨And.left, fun h ↦ ⟨h, x, rfl⟩⟩

/-- There are no infinite stabilizers exactly when all stabilizers are finite. -/
theorem infiniteStabilizers_eq_empty_iff :
    infiniteStabilizers G X = ∅ ↔ ∀ x : X, Finite (stabilizer G x) := by
  simp only [eq_empty_iff_forall_notMem, mem_infiniteStabilizers_iff, not_and, not_exists]
  refine ⟨fun h x ↦ not_infinite_iff_finite.1 fun hx ↦ h _ hx x rfl, ?_⟩
  rintro h _ hP x rfl
  exact not_finite_iff_infinite.2 hP (h x)

/-- A bijection that is equivariant along an isomorphism of the acting groups identifies the
infinite stabilizers. -/
theorem _root_.MulEquiv.infiniteStabilizers_eq_image_map (φ : G ≃* H) (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) :
    infiniteStabilizers H Y = Subgroup.map φ.toMonoidHom '' infiniteStabilizers G X := by
  have hstab (x : X) : stabilizer H (e x) = (stabilizer G x).map φ.toMonoidHom :=
    MulAction.stabilizer_eq_map_of_injOn φ.surjective e.injective.injOn (fun _ ↦ mem_univ _)
      fun g ↦ by simp [he]
  have hinf (P : Subgroup G) : Infinite (P.map φ.toMonoidHom) ↔ Infinite P :=
    (φ.subgroupMap P).symm.toEquiv.infinite_iff
  ext Q
  simp only [mem_infiniteStabilizers_iff, e.surjective.exists, mem_image, hstab]
  constructor
  · rintro ⟨hQ, x, rfl⟩
    exact ⟨_, ⟨(hinf _).1 hQ, x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨hP, x, rfl⟩, rfl⟩
    exact ⟨(hinf _).2 hP, x, rfl⟩

/-- The set of infinite stabilizers of an action is closed under conjugation. -/
@[simp]
theorem conj_smul_mem_infiniteStabilizers_iff (g : G) {P : Subgroup G} :
    MulAut.conj g • P ∈ infiniteStabilizers G X ↔ P ∈ infiniteStabilizers G X := by
  nth_rw 1 [(MulAut.conj g).infiniteStabilizers_eq_image_map (MulAction.toPerm (β := X) g)
    fun k x ↦ by simp [mul_smul], ← map_conj_eq_conj_smul]
  exact (Subgroup.map_injective (MulAut.conj g).injective).mem_set_image

end TauCeti
