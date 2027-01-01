/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.RepresentationTheory.Intertwining

/-!
# A representation as a homomorphism to the invertible endomorphisms

A representation `ρ` of a group `G` on a module `V` over `k` is also a group homomorphism
`Representation.asGroupHom` from `G` to the group `(V →ₗ[k] V)ˣ` of invertible endomorphisms of
`V`. This file collects basic facts about that homomorphism.

The centralizer of its image is the group of invertible equivariant endomorphisms of `ρ`
(`Representation.centralizerEquivUnits`).

## Main definitions

* `Representation.centralizerEquivUnits`: the centralizer of the image is the unit group of the
  algebra of endomorphisms of `ρ`.

## Main results

* `Representation.asGroupHom_injective`: for a faithful representation the homomorphism to the
  invertible endomorphisms is injective.
-/

public section

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- A faithful representation of a group is injective as a homomorphism to the group of invertible
endomorphisms. -/
theorem asGroupHom_injective (hρ : Function.Injective ρ) : Function.Injective ρ.asGroupHom :=
  fun g h hgh ↦ hρ (by simpa only [asGroupHom_apply] using congrArg Units.val hgh)

/-- **The centralizer of the image of `ρ` is the unit group of the endomorphism algebra of `ρ`**:
an invertible linear map commutes with every `ρ g` exactly when it is an invertible endomorphism
of `ρ`. -/
def centralizerEquivUnits :
    Subgroup.centralizer (Set.range ρ.asGroupHom) ≃* (IntertwiningMap ρ ρ)ˣ where
  toFun u :=
    { val := ⟨(u : (V →ₗ[k] V)ˣ), fun g ↦
        (congrArg Units.val (Subgroup.mem_centralizer_iff.1 u.property _ ⟨g, rfl⟩)).symm⟩
      inv := ⟨((u⁻¹ : Subgroup.centralizer (Set.range ρ.asGroupHom)) : (V →ₗ[k] V)ˣ), fun g ↦
        (congrArg Units.val (Subgroup.mem_centralizer_iff.1 (u⁻¹).property _ ⟨g, rfl⟩)).symm⟩
      val_inv := IntertwiningMap.ext (Units.mul_inv (u : (V →ₗ[k] V)ˣ))
      inv_val := IntertwiningMap.ext (Units.inv_mul (u : (V →ₗ[k] V)ˣ)) }
  invFun T := ⟨
    { val := (T : IntertwiningMap ρ ρ).toLinearMap
      inv := ((T⁻¹ : (IntertwiningMap ρ ρ)ˣ) : IntertwiningMap ρ ρ).toLinearMap
      val_inv := congrArg IntertwiningMap.toLinearMap T.mul_inv
      inv_val := congrArg IntertwiningMap.toLinearMap T.inv_mul },
    Subgroup.mem_centralizer_iff.2 <| by
      rintro _ ⟨g, rfl⟩
      exact Units.ext ((T : IntertwiningMap ρ ρ).isIntertwining' g).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem centralizerEquivUnits_apply_apply (u : Subgroup.centralizer (Set.range ρ.asGroupHom))
    (v : V) :
    (ρ.centralizerEquivUnits u : IntertwiningMap ρ ρ) v = (u : (V →ₗ[k] V)ˣ).val v :=
  (rfl)

@[simp]
theorem centralizerEquivUnits_symm_apply_apply (T : (IntertwiningMap ρ ρ)ˣ) (v : V) :
    (ρ.centralizerEquivUnits.symm T : (V →ₗ[k] V)ˣ).val v = (T : IntertwiningMap ρ ρ) v :=
  (rfl)

end Representation
