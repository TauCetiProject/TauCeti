/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign

/-!
# Kronecker products, conjugates and signs of orthonormal integral adelic matrices

An adelic matrix `M = (M_∞, M_f)` over a CM field `E` is orthonormal and integral
(`TauCeti.IsOrthoIntegral`) if `M_∞ᴴ M_∞ = 1` and the entries of `M_f` are integral finite adeles.
This file shows that the property is stable under Kronecker products and entrywise complex
conjugation, and that it holds for the pair `(diag(s), 1)` of a sign vector `s`, the form
`x* J x` that the frame `x` of a hermitian space pulls back at the infinite and at the finite
places.

## Main results

* `TauCeti.IsOrthoIntegral.kronecker`: the Kronecker product of two orthonormal integral adelic
  matrices is orthonormal and integral.
* `TauCeti.IsOrthoIntegral.map_star`: the entrywise conjugate of an orthonormal integral adelic
  matrix is orthonormal and integral.
* `TauCeti.isOrthoIntegral_diagonal_intCast`: for a sign vector `s`, the pair `(diag(s), 1)` is
  orthonormal and integral.

## References

`TauCeti.IsOrthoIntegral.kronecker` follows `New.Exchange.IsOrthoIntegral.kronecker` in
`src/Lib/Weil/MixedModel/AdaptedSplitting.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), which takes the Kronecker product with the
conjugate of the second factor; here the two operations are separate.
-/

public section

open Matrix NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {l m n o : Type*}

namespace IsOrthoIntegral

/-- **Kronecker products**: the Kronecker product of two orthonormal and integral adelic matrices
is orthonormal and integral. -/
theorem kronecker [Fintype l] [Fintype n] [DecidableEq m] [DecidableEq o]
    {M : Matrix l m (InfiniteAdeleRing E) × Matrix l m 𝔸ᶠ[E]}
    {N : Matrix n o (InfiniteAdeleRing E) × Matrix n o 𝔸ᶠ[E]} (hM : IsOrthoIntegral M)
    (hN : IsOrthoIntegral N) : IsOrthoIntegral (M.1 ⊗ₖ N.1, M.2 ⊗ₖ N.2) where
  conjTranspose_mul_self := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hM.conjTranspose_mul_self,
      hN.conjTranspose_mul_self, one_kronecker_one]
  mem_integralAdeles i j :=
    mul_mem (hM.mem_integralAdeles i.1 j.1) (hN.mem_integralAdeles i.2 j.2)

/-- **Conjugates**: the entrywise complex conjugate of an orthonormal and integral adelic matrix
is orthonormal and integral. -/
theorem map_star [Fintype m] [DecidableEq n]
    {M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]} (hM : IsOrthoIntegral M) :
    IsOrthoIntegral (M.1.map star, M.2.map star) where
  conjTranspose_mul_self := by
    -- `(M_∞.map star)ᴴ (M_∞.map star)` is the transpose of `M_∞ᴴ M_∞`.
    have h := congrArg transpose hM.conjTranspose_mul_self
    rw [transpose_mul, transpose_one, conjTranspose, ← transpose_map, transpose_transpose] at h
    have h_star : (M.1.map star)ᴴ = M.1ᵀ := by ext i j; simp
    rwa [h_star]
  mem_integralAdeles i j :=
    IsCMField.star_mem_integralAdeles_iff.2 (hM.mem_integralAdeles i j)

end IsOrthoIntegral

/-- **Signs**: for a sign vector `s : n → ℤˣ`, the pair `(diag(s), 1)` is orthonormal and
integral. -/
theorem isOrthoIntegral_diagonal_intCast [Fintype n] [DecidableEq n] (s : n → ℤˣ) :
    IsOrthoIntegral
      ((diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)), (1 : Matrix n n 𝔸ᶠ[E])) where
  conjTranspose_mul_self := (diagonal_intCast_units_mem_unitary s).1
  mem_integralAdeles := IsOrthoIntegral.one.mem_integralAdeles

end TauCeti
