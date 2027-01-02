/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.RepresentationTheory.AsAlgebraHom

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

/-- The centralizer of the image of `ρ` in the invertible endomorphisms consists of the units of the
commutant of the action of the monoid algebra. -/
private theorem centralizer_range_asGroupHom :
    Subgroup.centralizer (Set.range ρ.asGroupHom) =
      (Subalgebra.centralizer k (Set.range ρ.asAlgebraHom)).toSubmonoid.units := by
  have h : (Subalgebra.centralizer k (Set.range ρ.asAlgebraHom)).toSubmonoid =
      Submonoid.centralizer (Set.range ρ.asAlgebraHom) := by
    ext T
    rw [Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring,
      Subalgebra.mem_centralizer_iff, Submonoid.mem_centralizer_iff]
  ext u
  rw [h, Submonoid.mem_units_centralizer_iff, Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  refine .trans (forall_congr' fun g ↦ ?_) ρ.mem_centralizer_range_asAlgebraHom_iff.symm
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, asGroupHom_apply, commute_iff_eq, eq_comm]

/-- **The centralizer of the image of `ρ` is the unit group of the endomorphism algebra of `ρ`**:
an invertible linear map commutes with every `ρ g` exactly when it is an invertible endomorphism
of `ρ`. -/
noncomputable def centralizerEquivUnits :
    Subgroup.centralizer (Set.range ρ.asGroupHom) ≃* (IntertwiningMap ρ ρ)ˣ :=
  (MulEquiv.subgroupCongr (ρ.centralizer_range_asGroupHom)).trans <|
    (Submonoid.unitsEquivUnitsType _).trans
      (Units.mapEquiv (ρ.intertwiningMapEquivCentralizer.symm : _ ≃* IntertwiningMap ρ ρ))

@[simp]
theorem centralizerEquivUnits_apply_apply (u : Subgroup.centralizer (Set.range ρ.asGroupHom))
    (v : V) :
    (ρ.centralizerEquivUnits u : IntertwiningMap ρ ρ) v = (u : (V →ₗ[k] V)ˣ).val v := by
  rw [← IntertwiningMap.toLinearMap_apply, centralizerEquivUnits, MulEquiv.trans_apply,
    MulEquiv.trans_apply, Units.coe_mapEquiv, MulEquiv.coe_toMulEquiv,
    toLinearMap_intertwiningMapEquivCentralizer_symm_apply,
    Submonoid.val_unitsEquivUnitsType_apply_coe, Units.coeHom_apply, MulEquiv.subgroupCongr_apply]

@[simp]
theorem centralizerEquivUnits_symm_apply_apply (T : (IntertwiningMap ρ ρ)ˣ) (v : V) :
    (ρ.centralizerEquivUnits.symm T : (V →ₗ[k] V)ˣ).val v = (T : IntertwiningMap ρ ρ) v := by
  rw [← centralizerEquivUnits_apply_apply, MulEquiv.apply_symm_apply]

end Representation
