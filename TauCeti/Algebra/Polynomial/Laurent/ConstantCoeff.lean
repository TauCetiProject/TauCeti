/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# The constant coefficient modulo a square-zero ideal

The constant coefficient `C[T;T⁻¹] → C` is not multiplicative. It is multiplicative on Laurent
polynomials whose other coefficients lie in a square-zero ideal `J` of `C`. Hence a homomorphism
`Ψ : S → C[T;T⁻¹]` that is constant modulo `J` has a constant coefficient `S → C`, which is again
an algebra homomorphism. This is the averaging step in infinitesimal lifting arguments that are
equivariant for the multiplicative group.

## Main definitions

* `LaurentPolynomial.constantCoeffAlgHom`: the constant coefficient of a homomorphism to `C[T;T⁻¹]`
  that is constant modulo a square-zero ideal.
-/

public section

namespace LaurentPolynomial

variable {R S C : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [CommSemiring C] [Algebra R C]
  {J : Ideal C}

/-- The constant coefficient of a homomorphism `Ψ : S → C[T;T⁻¹]` whose nonconstant coefficients
lie in a square-zero ideal of `C`. It is an algebra homomorphism, because products of nonconstant
coefficients vanish. -/
noncomputable def constantCoeffAlgHom (Ψ : S →ₐ[R] C[T;T⁻¹]) (hJ : J ^ 2 = ⊥)
    (hΨ : ∀ s, ∀ n ≠ 0, (Ψ s).coeff n ∈ J) : S →ₐ[R] C where
  toFun s := (Ψ s).coeff 0
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul]
    exact AddMonoidAlgebra.coeff_zero_mul_of_coeff_mem hJ (hΨ a) (hΨ b)
  map_zero' := by simp
  map_add' a b := by simp
  commutes' r := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R C C[T;T⁻¹], ← C_eq_algebraMap, C_apply]
    simp

/-- The homomorphism `constantCoeffAlgHom` takes the constant coefficient. -/
@[simp]
theorem constantCoeffAlgHom_apply (Ψ : S →ₐ[R] C[T;T⁻¹]) (hJ : J ^ 2 = ⊥)
    (hΨ : ∀ s, ∀ n ≠ 0, (Ψ s).coeff n ∈ J) (s : S) :
    constantCoeffAlgHom Ψ hJ hΨ s = (Ψ s).coeff 0 :=
  (rfl)

end LaurentPolynomial
