/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Differential

/-!
# The tangent vector of a cocharacter

Let `G` be an affine monoid or group over a commutative ring `R` with coordinate bialgebra `H`, and
let `λ : 𝔾ₘ → G` be a cocharacter, given by `l : H →ₐc[R] R[T;T⁻¹]`. Its tangent vector is the image
`dλ(1)` of the unit tangent vector of `𝔾ₘ` in the tangent space of `G` at the identity, the dual of
the cotangent space. The coroot vectors `TauCeti.SplitMaximalTorus.corootVector` are defined by the
same image, as derivations with values in the counit algebra.

## Main definitions

* `TauCeti.Cocharacter.tangentVector`: the tangent vector `dλ(1)` of a cocharacter.

## Main results

* `TauCeti.Cocharacter.dualCotangentMap_tangentVector`: the tangent vector of the image of a
  cocharacter under a homomorphism.
* `TauCeti.MultiplicativeGroup.derivationComp_mapDomainBialgHom_mulRight`: the differential of the
  `n`-th power map of `𝔾ₘ` is multiplication by `n`.
* `TauCeti.Cocharacter.tangentVector_cocharacter`: for a cocharacter of a diagonalizable group
  `D(X) → G`, the tangent vector is a value of `BialgHom.tangentVector`.
* `TauCeti.Cocharacter.tangentVector_powCocharacter`: the tangent vector of a power of a
  cocharacter.
-/

public section

noncomputable section

open scoped LaurentPolynomial

namespace TauCeti.Cocharacter

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]

/-- **The tangent vector of a cocharacter** `λ : 𝔾ₘ → G`: the image `dλ(1)` in the tangent space of
`G` at the identity of the unit tangent vector of `𝔾ₘ`. -/
def tangentVector (l : H →ₐc[R] R[T;T⁻¹]) : Module.Dual R (Bialgebra.CotangentSpace R H) :=
  Derivation.cotangentLinearEquiv.symm
    (derivationComp l (MultiplicativeGroup.tangentLinearEquiv.symm 1))

/-- The tangent vector of a cocharacter is the image of the unit tangent vector of `𝔾ₘ`. -/
theorem tangentVector_def (l : H →ₐc[R] R[T;T⁻¹]) :
    tangentVector l = Derivation.cotangentLinearEquiv.symm
      (derivationComp l (MultiplicativeGroup.tangentLinearEquiv.symm 1)) :=
  (rfl)

/-- The derivation defined by the tangent vector of a cocharacter is the image of the unit tangent
vector of `𝔾ₘ`. -/
@[simp]
theorem cotangentLinearEquiv_tangentVector (l : H →ₐc[R] R[T;T⁻¹]) :
    Derivation.cotangentLinearEquiv (tangentVector l) =
      derivationComp l (MultiplicativeGroup.tangentLinearEquiv.symm (1 : R)) := by
  rw [tangentVector_def, LinearEquiv.apply_symm_apply]

/-- The value of the tangent vector of a cocharacter on the class of a coordinate `a` is the
derivative of `l a` along the unit tangent vector of `𝔾ₘ`. -/
theorem tangentVector_cotangentMap (l : H →ₐc[R] R[T;T⁻¹]) (a : H) :
    tangentVector l (Bialgebra.cotangentMap R H a) =
      Bialgebra.CounitAlgebra.algEquivSelf R R[T;T⁻¹] R
        (MultiplicativeGroup.tangentLinearEquiv.symm (1 : R) (l a)) := by
  rw [← Derivation.algEquivSelf_cotangentLinearEquiv_apply, cotangentLinearEquiv_tangentVector,
    algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom]

/-- **The differential of the `n`-th power map of `𝔾ₘ`** is multiplication by `n`. -/
theorem _root_.TauCeti.MultiplicativeGroup.derivationComp_mapDomainBialgHom_mulRight {B : Type*}
    [Ring B] [Algebra R B] (n : ℤ)
    (d : Derivation R R[T;T⁻¹] (Bialgebra.CounitAlgebra R R[T;T⁻¹] B)) :
    derivationComp (B := B) (AddMonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.mulRight n)) d =
      n • d := by
  apply (MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).injective
  have hT : (AddMonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.mulRight n) :
      R[T;T⁻¹] →ₐ[R] R[T;T⁻¹]) (LaurentPolynomial.T 1) = LaurentPolynomial.T n := by
    rw [BialgHom.coe_toAlgHom, LaurentPolynomial.T, AddMonoidAlgebra.mapDomainBialgHom_single,
      AddMonoidHom.mulRight_apply, one_mul, LaurentPolynomial.T]
  rw [MultiplicativeGroup.tangentLinearEquiv_apply, algEquivSelf_derivationComp_apply, hT,
    MultiplicativeGroup.derivation_T_zsmul, map_zsmul, map_zsmul,
    MultiplicativeGroup.tangentLinearEquiv_apply]

/-- **The tangent vector of a power of a cocharacter**: the differential of `u ↦ λ(uⁿ)` sends the
unit tangent vector to `n dλ(1)`. -/
@[simp]
theorem tangentVector_powCocharacter (l : H →ₐc[R] R[T;T⁻¹]) (n : ℤ) :
    tangentVector (l.powCocharacter n) = n • tangentVector l := by
  have hl : l.powCocharacter n =
      (AddMonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.mulRight n)).comp l := by
    ext h k : 2
    simp
  rw [tangentVector_def, tangentVector_def, hl, derivationComp_comp, LinearMap.comp_apply,
    MultiplicativeGroup.derivationComp_mapDomainBialgHom_mulRight, map_zsmul, map_zsmul]

/-- The tangent vector of the opposite cocharacter is the negative of the tangent vector. -/
@[simp]
theorem tangentVector_oppositeCocharacter (l : H →ₐc[R] R[T;T⁻¹]) :
    tangentVector l.oppositeCocharacter = -tangentVector l := by
  rw [← BialgHom.powCocharacter_neg_one, tangentVector_powCocharacter, neg_one_zsmul]

variable (R H) in
/-- The tangent vector of the trivial cocharacter is zero. -/
@[simp]
theorem tangentVector_trivialCocharacter : tangentVector (trivialCocharacter R H) = 0 := by
  rw [tangentVector_def, trivialCocharacter_def,
    derivationComp_unitBialgHom_comp_counitBialgHom, LinearMap.zero_apply, map_zero]

/-- **Naturality of the tangent vector**: the differential of a homomorphism `f` sends the tangent
vector of a cocharacter `λ` to the tangent vector of `f ∘ λ`. -/
@[simp]
theorem dualCotangentMap_tangentVector {K : Type*} [CommRing K] [Bialgebra R K] (φ : H →ₐc[R] K)
    (l : K →ₐc[R] R[T;T⁻¹]) :
    Derivation.dualCotangentMap φ (tangentVector l) = tangentVector (l.comp φ) := by
  rw [tangentVector_def, tangentVector_def, Derivation.dualCotangentMap_cotangentLinearEquiv_symm,
    derivationComp_comp, LinearMap.comp_apply]

/-- **The tangent vector of a cocharacter of a diagonalizable group.** For a homomorphism
`D(X) → G` and a cocharacter `ψ : X → ℤ` of `D(X)`, the tangent vector of `𝔾ₘ → D(X) → G` is the
image of the tangent vector of `D(X)` with derivative `ψ x` at each character `x`. -/
theorem tangentVector_cocharacter {X : Type*} [AddCommGroup X]
    (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X)) (ψ : X →+ ℤ) :
    tangentVector (π.cocharacter ψ.toMultiplicative) =
      π.tangentVector (Algebra.linearMap ℤ R ∘ₗ ψ.toIntLinearMap) := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).injective
  rw [cotangentLinearEquiv_tangentVector, BialgHom.cotangentLinearEquiv_tangentVector,
    ← BialgHom.cocharacter_id_comp, derivationComp_comp, LinearMap.comp_apply]
  congr 1
  rw [LinearEquiv.eq_symm_apply]
  ext x
  rw [DiagonalizableGroup.tangentLinearEquiv_apply,
    BialgHom.algEquivSelf_derivationComp_cocharacter _ _ _ (BialgHom.id_apply R _ _)]
  simp [DiagonalizableGroup.pairing_def]

end TauCeti.Cocharacter
