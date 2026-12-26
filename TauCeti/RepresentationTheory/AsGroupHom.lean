/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Basic
import TauCeti.LinearAlgebra.SpecialLinearGroup

/-!
# A representation as a homomorphism to the invertible endomorphisms

A representation `ρ` of a group `G` on a module `V` over `k` is also a group homomorphism
`Representation.asGroupHom` from `G` to the group `(V →ₗ[k] V)ˣ` of invertible endomorphisms of
`V`. This file collects basic facts about that homomorphism.

## Main results

* `Representation.asGroupHom_injective`: for a faithful representation the homomorphism to the
  invertible endomorphisms is injective.
* `Representation.range_toGeneralLinearGroup_le_range_asGroupHom_dual_iff`: the image of the dual
  of `ρ` contains `SL(V*)` exactly when the image of `ρ` contains `SL(V)`.
-/

public section

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- A faithful representation of a group is injective as a homomorphism to the group of invertible
endomorphisms. -/
theorem asGroupHom_injective (hρ : Function.Injective ρ) : Function.Injective ρ.asGroupHom :=
  fun g h hgh ↦ hρ (by simpa only [asGroupHom_apply] using congrArg Units.val hgh)

/-- **Containing the special linear group is invariant under duality.** For a representation `ρ` of
a group on a finite free module `V`, the image of the dual representation contains `SL(V*)` exactly
when the image of `ρ` contains `SL(V)`. -/
theorem range_toGeneralLinearGroup_le_range_asGroupHom_dual_iff {R G V : Type*} [CommRing R]
    [Group G] [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) :
    (SpecialLinearGroup.toGeneralLinearGroup (R := R) (V := Module.Dual R V)).range ≤
        ρ.dual.asGroupHom.range ↔
      (SpecialLinearGroup.toGeneralLinearGroup (R := R) (V := V)).range ≤ ρ.asGroupHom.range := by
  -- `g` acts on the dual by the transpose of `A` exactly when `g⁻¹` acts on `V` by `A`.
  have key (A : SpecialLinearGroup R V) (g : G) :
      ρ.dual.asGroupHom g = SpecialLinearGroup.toGeneralLinearGroup A.dualMap ↔
        ρ.asGroupHom g⁻¹ = SpecialLinearGroup.toGeneralLinearGroup A := by
    simp only [Units.ext_iff, LinearMap.ext_iff, SpecialLinearGroup.coe_toGeneralLinearGroup_apply,
      asGroupHom_apply]
    rw [forall_comm]
    refine forall_congr' fun v ↦ ?_
    rw [← (Module.eval_apply_injective (V := V) R).eq_iff, LinearMap.ext_iff]
    simp [Module.Dual.transpose_apply]
  simp only [IsMemLE.le_iff_mem_imp_mem, MonoidHom.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, SpecialLinearGroup.dualMap_surjective.forall, key]
  exact forall_congr' fun A ↦
    (inv_surjective.exists (p := (ρ.asGroupHom · = SpecialLinearGroup.toGeneralLinearGroup A))).symm

end Representation
