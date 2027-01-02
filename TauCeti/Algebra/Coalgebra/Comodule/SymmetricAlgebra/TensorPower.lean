/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Transport
public import TauCeti.LinearAlgebra.SymmetricPower.Algebra

/-!
# The symmetric tensor powers of a comodule

Let `M` be a right comodule over a commutative bialgebra `H`. The homogeneous elements of degree
`n` of `SymmetricAlgebra R M` form a comodule (`TauCeti.Comodule.symmetricPower`). This file
carries that structure to the symmetric tensor power `Sym[R]^n M` along
`SymmetricPower.equivHomogeneous`. It is the structure for which multiplication of generators
`Sym[R]^n M → SymmetricAlgebra R M` is a morphism of comodules.

## Main declarations

* `TauCeti.Comodule.symmetricTensorPower`: the comodule structure on `Sym[R]^n M`.
* `TauCeti.Comodule.Hom.symmetricTensorPowerToSymmetricAlgebra`: the inclusion
  `SymmetricPower.toSymmetricAlgebra` of `Sym[R]^n M` in the symmetric algebra, as a comodule
  morphism.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Comodule

variable {R H M : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]

attribute [local instance] symmetricAlgebra symmetricPower

variable (R H M) in
/-- The `n`th symmetric tensor power `Sym[R]^n M` of a comodule, with the coaction carried from the
homogeneous elements of degree `n` of the symmetric algebra (`TauCeti.Comodule.symmetricPower`) by
`SymmetricPower.equivHomogeneous`. This is not a global instance: select it explicitly, as with
`TauCeti.Comodule.symmetricPower`. -/
@[implicit_reducible]
noncomputable def symmetricTensorPower (n : ℕ) : Comodule R H (Sym[R]^n M) :=
  Transport (SymmetricPower.equivHomogeneous n).symm

attribute [local instance] symmetricTensorPower

/-- The coaction on a symmetric tensor power is transported from the homogeneous elements of the
symmetric algebra. -/
@[simp]
theorem symmetricTensorPower_coact (n : ℕ) :
    coact (R := R) (C := H) (M := Sym[R]^n M) =
      transportCoact (SymmetricPower.equivHomogeneous n).symm :=
  transport_coact _

namespace Hom

variable (R H M) in
/-- The inclusion of a symmetric tensor power in the symmetric algebra, by multiplication of
generators, as a comodule morphism. -/
noncomputable def symmetricTensorPowerToSymmetricAlgebra (n : ℕ) :
    Hom R H (Sym[R]^n M) (SymmetricAlgebra R M) :=
  (symmetricPowerSubtype R H M n).comp
    (transportInvHom (SymmetricPower.equivHomogeneous n).symm)

/-- The inclusion of a symmetric tensor power in the symmetric algebra is multiplication of
generators. -/
@[simp]
theorem symmetricTensorPowerToSymmetricAlgebra_apply (n : ℕ) (x : Sym[R]^n M) :
    symmetricTensorPowerToSymmetricAlgebra R H M n x =
      SymmetricPower.toSymmetricAlgebra R M n x := by
  rw [symmetricTensorPowerToSymmetricAlgebra, comp_apply, transportInvHom_apply,
    symmetricPowerSubtype_apply, LinearEquiv.symm_symm, SymmetricPower.coe_equivHomogeneous_apply]

/-- The linear map underlying the inclusion of a symmetric tensor power in the symmetric algebra
is `SymmetricPower.toSymmetricAlgebra`. -/
@[simp]
theorem symmetricTensorPowerToSymmetricAlgebra_toLinearMap (n : ℕ) :
    (symmetricTensorPowerToSymmetricAlgebra R H M n).toLinearMap =
      SymmetricPower.toSymmetricAlgebra R M n :=
  LinearMap.ext (symmetricTensorPowerToSymmetricAlgebra_apply n)

end Hom

end Comodule

end TauCeti
