/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso

/-!
# Exterior and symmetric powers in the category of finitely generated comodules

The zeroth exterior power and the zeroth symmetric power of a comodule over a commutative bialgebra
are the unit of the monoidal category of finitely generated comodules. The comodule itself need not
be finitely generated.

## Main definitions

* `TauCeti.FGComoduleCat.exteriorPowerZeroIso`, `TauCeti.FGComoduleCat.symmetricPowerZeroIso`: the
  zeroth exterior and symmetric powers are the unit comodule.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v

section Exterior

variable (R : Type u) [CommRing R] (H : Type v) [CommSemiring H] [Bialgebra R H]
  (V : Type u) [AddCommGroup V] [Module R V] [Comodule R H V]

attribute [local instance] Comodule.exteriorPower

/-- The zeroth exterior power of a comodule is the unit comodule. -/
noncomputable def exteriorPowerZeroIso :
    haveI : Module.Finite R (⋀[R]^0 V) := .equiv (exteriorPower.zeroEquiv R V).symm
    of (R := R) (C := H) (⋀[R]^0 V) ≅ 𝟙_ (FGComoduleCat.{u, v, u} R H) :=
  haveI : Module.Finite R (⋀[R]^0 V) := .equiv (exteriorPower.zeroEquiv R V).symm
  (exteriorPower.zeroEquiv R V).toFGComoduleCatTensorUnitIso fun x ↦ by
    rw [Comodule.exteriorPower_coact, Comodule.exteriorPowerCoact_zero]

@[simp]
theorem exteriorPowerZeroIso_hom_apply (x : ⋀[R]^0 V) :
    (exteriorPowerZeroIso R H V).hom x = exteriorPower.zeroEquiv R V x :=
  LinearEquiv.toFGComoduleCatTensorUnitIso_hom_apply ..

@[simp]
theorem exteriorPowerZeroIso_inv_apply (r : R) :
    (exteriorPowerZeroIso R H V).inv r = (exteriorPower.zeroEquiv R V).symm r :=
  LinearEquiv.toFGComoduleCatTensorUnitIso_inv_apply ..

end Exterior

section Symmetric

variable (R : Type u) [CommSemiring R] (H : Type v) [CommSemiring H] [Bialgebra R H]
  (V : Type u) [AddCommMonoid V] [Module R V] [Comodule R H V]

attribute [local instance] Comodule.symmetricPower

/-- The zeroth symmetric power of a comodule is the unit comodule. -/
noncomputable def symmetricPowerZeroIso :
    haveI : Module.Finite R (SymmetricAlgebra.homogeneousSubmodule R V 0) :=
      .equiv (SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R V).symm
    of (R := R) (C := H) (SymmetricAlgebra.homogeneousSubmodule R V 0) ≅
      𝟙_ (FGComoduleCat.{u, v, u} R H) :=
  haveI : Module.Finite R (SymmetricAlgebra.homogeneousSubmodule R V 0) :=
    .equiv (SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R V).symm
  (SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R V).toFGComoduleCatTensorUnitIso fun x ↦ by
    rw [Comodule.symmetricPower_coact, Comodule.symmetricPowerCoact_zero]

@[simp]
theorem symmetricPowerZeroIso_hom_apply (x : SymmetricAlgebra.homogeneousSubmodule R V 0) :
    (symmetricPowerZeroIso R H V).hom x = SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R V x :=
  LinearEquiv.toFGComoduleCatTensorUnitIso_hom_apply ..

@[simp]
theorem symmetricPowerZeroIso_inv_apply (r : R) :
    (symmetricPowerZeroIso R H V).inv r =
      (SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R V).symm r :=
  LinearEquiv.toFGComoduleCatTensorUnitIso_inv_apply ..

end Symmetric

end TauCeti.FGComoduleCat
