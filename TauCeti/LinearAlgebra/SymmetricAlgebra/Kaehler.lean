/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Basic

/-!
# Kähler differentials of symmetric algebras

For a module `M` over a commutative ring `R`, the Kähler differentials of `SymmetricAlgebra R M`
are the extension of scalars of `M`: the differential of the generator `ι m` corresponds to
`1 ⊗ₜ m`. This is the coordinate-free form of the statement that the differentials of a polynomial
algebra are free on the differentials of the variables.

## Main definitions

* `SymmetricAlgebra.kaehlerDifferentialEquiv`: the `SymmetricAlgebra R M`-linear equivalence
  `Ω[SymmetricAlgebra R M⁄R] ≃ SymmetricAlgebra R M ⊗[R] M`.

## References

* R. Hartshorne, *Algebraic Geometry*, Example II.8.2.1, for the case of a polynomial algebra.
* `SymmetricAlgebra.kaehlerDifferentialEquiv` is adapted from Moritz Firsching's closed Tau Ceti PR
  [#43140](https://github.com/TauCetiProject/TauCeti/pull/43140).
-/

public section

noncomputable section

open KaehlerDifferential TensorProduct

namespace SymmetricAlgebra

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The Kähler differentials of `SymmetricAlgebra R M` over `R` are the extension of scalars
`SymmetricAlgebra R M ⊗[R] M`, with `D (ι m)` corresponding to `1 ⊗ₜ m`. -/
def kaehlerDifferentialEquiv :
    Ω[SymmetricAlgebra R M⁄R] ≃ₗ[SymmetricAlgebra R M] SymmetricAlgebra R M ⊗[R] M :=
  LinearEquiv.ofLinearMap
    (mkDerivation (TensorProduct.mk R (SymmetricAlgebra R M) M 1)).liftKaehlerDifferential
    (((D R (SymmetricAlgebra R M)).toLinearMap ∘ₗ ι R M).liftBaseChange (SymmetricAlgebra R M))
    (by ext; simp)
    (Derivation.liftKaehlerDifferential_unique _ _ <| derivation_ext fun m ↦ by simp)

variable {R M}

/-- `kaehlerDifferentialEquiv` sends the differential of a generator `ι R M m` to `1 ⊗ₜ m`. -/
@[simp]
theorem kaehlerDifferentialEquiv_D_ι (m : M) :
    kaehlerDifferentialEquiv R M (D R (SymmetricAlgebra R M) (ι R M m)) = 1 ⊗ₜ[R] m := by
  simp [kaehlerDifferentialEquiv]

/-- The inverse of `kaehlerDifferentialEquiv` sends `s ⊗ₜ m` to `s • D (ι R M m)`. -/
@[simp]
theorem kaehlerDifferentialEquiv_symm_tmul (s : SymmetricAlgebra R M) (m : M) :
    (kaehlerDifferentialEquiv R M).symm (s ⊗ₜ[R] m) =
      s • D R (SymmetricAlgebra R M) (ι R M m) := by
  simp [kaehlerDifferentialEquiv]

end SymmetricAlgebra
