/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent

/-!
# The tangent vector of a cocharacter

Let `G` be an affine monoid or group over a commutative ring `R` with coordinate bialgebra `H`, and
let `λ : 𝔾ₘ → G` be a cocharacter, given by `l : H →ₐc[R] R[T;T⁻¹]`. Its tangent vector is the image
`dλ(1)` of the unit tangent vector of `𝔾ₘ` in the tangent space of `G` at the identity, the dual of
the cotangent space. For a coroot this is the coroot vector, read on the dual of the cotangent
space.

## Main definitions

* `TauCeti.Cocharacter.tangentVector`: the tangent vector `dλ(1)` of a cocharacter.

## Main results

* `TauCeti.Cocharacter.tangentVector_comp`: the tangent vector of the image of a cocharacter under a
  homomorphism.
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

/-- **The tangent vector of a composite**: the differential of a homomorphism `f` sends the tangent
vector of a cocharacter `λ` to the tangent vector of `f ∘ λ`. -/
theorem tangentVector_comp {K : Type*} [CommRing K] [Bialgebra R K] (φ : H →ₐc[R] K)
    (l : K →ₐc[R] R[T;T⁻¹]) :
    tangentVector (l.comp φ) = Derivation.dualCotangentMap φ (tangentVector l) := by
  rw [tangentVector_def, tangentVector_def, Derivation.dualCotangentMap_cotangentLinearEquiv_symm,
    derivationComp_comp, LinearMap.comp_apply]

end TauCeti.Cocharacter
