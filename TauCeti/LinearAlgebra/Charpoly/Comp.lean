/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# The characteristic polynomials of `g ∘ f` and `f ∘ g`

For linear maps `f : M → N` and `g : N → M` between finite free modules over a commutative ring,
the endomorphisms `g ∘ f` of `M` and `f ∘ g` of `N` have the same characteristic polynomial up to
a power of `X` accounting for the difference of the ranks
(`LinearMap.X_pow_finrank_mul_charpoly_comp_comm`). When `N` has the smaller rank, this writes the
characteristic polynomial of `g ∘ f` as a power of `X` times that of `f ∘ g`
(`LinearMap.charpoly_comp_comm_of_le`), and there is a version for the shifted endomorphisms
`g ∘ f - μ` and `f ∘ g - μ` (`LinearMap.charpoly_comp_sub_smul_one`). When the ranks agree the two
characteristic polynomials are equal (`LinearMap.charpoly_comp_comm`). Read in bases, this is
Mathlib's `Matrix.charpoly_mul_comm'` for rectangular matrices.

A typical use is a pair of endomorphisms `A = g ∘ f` and `B = f ∘ g` which are conjugate only
through maps that are not invertible, such as the derivatives of local maps that are inverse to
each other only on a submanifold.
-/

public section

open Module Polynomial

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- For linear maps `f : M → N` and `g : N → M` between finite free modules, the characteristic
polynomials of `g ∘ f` and `f ∘ g` agree after multiplying by `X` to the rank of the other
module. -/
theorem X_pow_finrank_mul_charpoly_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    X ^ finrank R N * (g ∘ₗ f).charpoly = X ^ finrank R M * (f ∘ₗ g).charpoly := by
  nontriviality R
  let bM := Module.finBasis R M
  let bN := Module.finBasis R N
  rw [← charpoly_toMatrix (g ∘ₗ f) bM, ← charpoly_toMatrix (f ∘ₗ g) bN, toMatrix_comp bM bN bM,
    toMatrix_comp bN bM bN]
  simpa using Matrix.charpoly_mul_comm' (toMatrix bN bM g) (toMatrix bM bN f)

/-- For linear maps `f : M → N` and `g : N → M` between finite free modules, where the rank of `N`
is at most that of `M`, the characteristic polynomial of `g ∘ f` is that of `f ∘ g` times `X` to the
difference of the ranks. This is Mathlib's `Matrix.charpoly_mul_comm_of_le` for linear maps. -/
theorem charpoly_comp_comm_of_le (f : M →ₗ[R] N) (g : N →ₗ[R] M) (h : finrank R N ≤ finrank R M) :
    (g ∘ₗ f).charpoly = X ^ (finrank R M - finrank R N) * (f ∘ₗ g).charpoly := by
  apply (isRegular_X_pow (finrank R N)).left
  simp only [X_pow_finrank_mul_charpoly_comp_comm f g, ← mul_assoc, ← pow_add,
    Nat.add_sub_cancel' h]

/-- For linear maps `f : M → N` and `g : N → M` between finite free modules, where the rank of `N`
is at most that of `M`, and a scalar `μ`, the characteristic polynomial of `g ∘ f - μ` is that of
`f ∘ g - μ` times `X + μ` to the difference of the ranks. -/
theorem charpoly_comp_sub_smul_one (f : M →ₗ[R] N) (g : N →ₗ[R] M) (μ : R)
    (h : finrank R N ≤ finrank R M) :
    (g ∘ₗ f - μ • 1).charpoly =
      (X + C μ) ^ (finrank R M - finrank R N) * (f ∘ₗ g - μ • 1).charpoly := by
  simp [charpoly_sub_smul, charpoly_comp_comm_of_le f g h]

/-- For linear maps `f : M → N` and `g : N → M` between finite free modules of the same rank, the
endomorphisms `g ∘ f` and `f ∘ g` have the same characteristic polynomial. -/
theorem charpoly_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) (h : finrank R M = finrank R N) :
    (g ∘ₗ f).charpoly = (f ∘ₗ g).charpoly := by
  simpa [h] using charpoly_comp_comm_of_le f g h.ge

end LinearMap
