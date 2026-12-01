/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.HilbertIdeal
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module

/-!
# Transport of the coadjoint Hilbert ideal across Lie equivalences

A Lie algebra equivalence `e : L₁ ≃ₗ⁅R⁆ L₂` induces an algebra equivalence
`S(L₁*) ≃ₐ[R] S(L₂*)` (`TauCeti.SymmetricAlgebra.dualSymmetricEquivOfLieEquiv`) via the dual map
of `e.symm`. Combining invariant transport (`LieEquiv.map_lieInvariants_dual`) with naturality of
the Hilbert ideal (`Subalgebra.map_symmetricAlgebraHilbertIdeal`) shows that this equivalence maps
the Hilbert ideal of `S(L₁*)^L₁` onto that of `S(L₂*)^L₂`.

## Main declarations

* `TauCeti.SymmetricAlgebra.dualSymmetricEquivOfLieEquiv`: the algebra equivalence
  `S(L₁*) ≃ₐ[R] S(L₂*)` induced by a Lie algebra equivalence `L₁ ≃ₗ⁅R⁆ L₂`.
* `TauCeti.SymmetricAlgebra.map_symmetricAlgebraHilbertIdeal_of_lieEquiv`: transport of the
  coadjoint Hilbert ideal under `dualSymmetricEquivOfLieEquiv`.
-/

public section

namespace TauCeti.SymmetricAlgebra

open Module

/-- The algebra equivalence `S(L₁*) ≃ₐ[R] S(L₂*)` induced by a Lie algebra equivalence
`L₁ ≃ₗ⁅R⁆ L₂` via the dual map of its inverse. -/
noncomputable def dualSymmetricEquivOfLieEquiv {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] (e : L₁ ≃ₗ⁅R⁆ L₂) :
    _root_.SymmetricAlgebra R (Dual R L₁) ≃ₐ[R] _root_.SymmetricAlgebra R (Dual R L₂) :=
  _root_.SymmetricAlgebra.mapEquiv R e.symm.toLinearEquiv.dualMap

/-- The underlying algebra homomorphism of `dualSymmetricEquivOfLieEquiv e` is the functorial
symmetric-algebra map of `e.symm.toLinearEquiv.dualMap`. -/
@[simp]
theorem dualSymmetricEquivOfLieEquiv_toAlgHom {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] (e : L₁ ≃ₗ⁅R⁆ L₂) :
    (dualSymmetricEquivOfLieEquiv e).toAlgHom =
      _root_.SymmetricAlgebra.map R
        (e.symm.toLinearEquiv.dualMap : Dual R L₁ →ₗ[R] Dual R L₂) := by
  unfold dualSymmetricEquivOfLieEquiv
  exact _root_.SymmetricAlgebra.mapEquiv_toAlgHom R e.symm.toLinearEquiv.dualMap

/-- Transport of the coadjoint Hilbert ideal across a Lie algebra equivalence. -/
theorem map_symmetricAlgebraHilbertIdeal_of_lieEquiv {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] (e : L₁ ≃ₗ⁅R⁆ L₂) :
    (lieInvariants R L₁ (Dual R L₁)).symmetricAlgebraHilbertIdeal.map
        (dualSymmetricEquivOfLieEquiv e).toRingHom =
      (lieInvariants R L₂ (Dual R L₂)).symmetricAlgebraHilbertIdeal := by
  have hring :
      (dualSymmetricEquivOfLieEquiv e).toRingHom =
        (_root_.SymmetricAlgebra.map R
          (e.symm.toLinearEquiv.dualMap : Dual R L₁ →ₗ[R] Dual R L₂) : _ →+* _) := by
    rw [← AlgHom.toRingHom_eq_coe]
    exact congrArg AlgHom.toRingHom (dualSymmetricEquivOfLieEquiv_toAlgHom e)
  rw [hring]
  exact (Subalgebra.map_symmetricAlgebraHilbertIdeal _ _).trans
    (congrArg Subalgebra.symmetricAlgebraHilbertIdeal e.map_lieInvariants_dual)

end TauCeti.SymmetricAlgebra
