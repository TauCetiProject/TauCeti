/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# The coefficient at the identity modulo a square-zero ideal

The coefficient at the identity `C[M] → C` of a monoid algebra is not multiplicative. It is
multiplicative on the elements whose other coefficients lie in a square-zero ideal `J` of `C`.
Hence a homomorphism `Ψ : S → C[M]` that is constant modulo `J` has a coefficient at the identity
`S → C`, which is again an algebra homomorphism. For Laurent polynomials this is the constant
coefficient, and it is the averaging step in infinitesimal lifting arguments that are equivariant
for the multiplicative group.

## Main definitions

* `AlgHom.coeffOne`: the coefficient at the identity of a homomorphism to `C[M]` that is constant
  modulo a square-zero ideal, with additive version `AlgHom.coeffZero`.
-/

public section

namespace AlgHom

variable {R S C M : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [CommSemiring C]
  [Algebra R C] [Monoid M] {J : Ideal C}

/-- The coefficient at the identity of a homomorphism `Ψ : S → C[M]` whose other coefficients lie
in a square-zero ideal of `C`. It is an algebra homomorphism, because products of the other
coefficients vanish. -/
@[to_additive (dont_translate := R S C)
/-- The coefficient at zero of a homomorphism `Ψ : S → C[M]` whose other coefficients lie in a
square-zero ideal of `C`. It is an algebra homomorphism, because products of the other coefficients
vanish. For Laurent polynomials this is the constant coefficient. -/]
noncomputable def coeffOne (Ψ : S →ₐ[R] MonoidAlgebra C M) (hJ : J ^ 2 = ⊥)
    (hΨ : ∀ s, ∀ m ≠ 1, (Ψ s).coeff m ∈ J) : S →ₐ[R] C where
  toFun s := (Ψ s).coeff 1
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul]
    exact MonoidAlgebra.coeff_one_mul_of_coeff_mem hJ (hΨ a) (hΨ b)
  map_zero' := by simp
  map_add' a b := by simp
  commutes' r := by simp

/-- The homomorphism `AlgHom.coeffOne` takes the coefficient at the identity. -/
@[to_additive (dont_translate := R S C) (attr := simp)
/-- The homomorphism `AlgHom.coeffZero` takes the coefficient at zero. -/]
theorem coeffOne_apply (Ψ : S →ₐ[R] MonoidAlgebra C M) (hJ : J ^ 2 = ⊥)
    (hΨ : ∀ s, ∀ m ≠ 1, (Ψ s).coeff m ∈ J) (s : S) :
    Ψ.coeffOne hJ hΨ s = (Ψ s).coeff 1 :=
  (rfl)

end AlgHom
