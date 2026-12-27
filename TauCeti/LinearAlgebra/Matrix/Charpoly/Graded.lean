/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Characteristic polynomials of matrices of homogeneous elements of degree one

Let `𝒜` be a grading of a commutative ring `A` by additive subgroups and let `M` be an `n × n`
matrix whose entries lie in `𝒜 1`. The coefficient of `X ^ i` in the characteristic polynomial
of `M` is, up to sign, the sum of the principal minors of size `card n - i`, so it lies in
`𝒜 (card n - i)` (`Matrix.charpoly_coeff_mem_graded`). This follows from the homogeneity of the
coefficients of the universal characteristic polynomial,
`Matrix.charpoly.univ_coeff_isHomogeneous`.

For instance, the coefficients of the characteristic polynomial of a generic matrix of linear
functions on a vector space are homogeneous polynomial functions.
-/

public section

namespace Matrix

variable {n A σ : Type*} [Fintype n] [DecidableEq n] [CommRing A] [SetLike σ A]
  [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [SetLike.GradedMonoid 𝒜]

/-- **The characteristic polynomial of a matrix of elements of degree one is homogeneous.** If the
entries of `M` lie in the degree-one piece of a grading `𝒜`, the coefficient of `X ^ i` in the
characteristic polynomial of `M` lies in the piece of degree `j`, where `i + j = card n`. -/
theorem charpoly_coeff_mem_graded {M : Matrix n n A} (hM : ∀ i j, M i j ∈ 𝒜 1) {i j : ℕ}
    (h : i + j = Fintype.card n) : M.charpoly.coeff i ∈ 𝒜 j := by
  -- Evaluate the universal characteristic polynomial, defined over `ℤ`, at the entries of `M`.
  have hcurry : Matrix.of (Function.uncurry (Matrix.of.symm M)).curry = M := by
    rw [Function.curry_uncurry, Equiv.apply_symm_apply]
  rw [← hcurry, ← charpoly.univ_coeff_eval₂Hom n (Int.castRingHom A), MvPolynomial.coe_eval₂Hom]
  exact (charpoly.univ_coeff_isHomogeneous ℤ n i j h).eval₂_mem
    (SetLike.intCast_mem_graded 𝒜) fun p ↦ by
      simpa only [Function.uncurry_def, Matrix.of_symm_apply, Pi.one_apply] using hM p.1 p.2

end Matrix
