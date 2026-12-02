/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.LinearAlgebra.Matrix.Realify

/-!
# Complex matrix maps in real Euclidean coordinates

Splitting real and imaginary coordinates intertwines a complex matrix map with the
Euclidean linear map of its realification. This identity transports complex linear
images to real coordinates, including rectangular maps. In the same coordinates,
multiplication by `i` is the standard complex structure `Matrix.J`, and the symplectic
form `Im ⟪·, ·⟫` of `ℂⁿ` is the form of `Matrix.J`.
-/

public section

open scoped Matrix

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Splitting a complex matrix-vector product into real and imaginary blocks gives the
Euclidean action of the realified matrix. -/
theorem complexToRealEuclidean_mulVec (L : Matrix κ ι ℂ) (z : ι → ℂ) :
    complexToRealEuclidean κ (L *ᵥ z) =
      L.realify.toEuclideanLin (complexToRealEuclidean ι z) := by
  ext k
  cases k <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Complex.mul_re, Complex.mul_im,
      Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

omit [DecidableEq ι] in
/-- `TauCeti.complexToRealEuclidean_mulVec` with plain functions `ι ⊕ ι → ℝ` as real
coordinates: the real and imaginary blocks of a complex matrix-vector product are the action of
the realified matrix on the blocks of the vector. -/
theorem complexToRealPi_mulVec (L : Matrix κ ι ℂ) (z : ι → ℂ) :
    complexToRealPi κ (L *ᵥ z) = L.realify *ᵥ complexToRealPi ι z := by
  classical
  simpa [ofLp_complexToRealEuclidean] using
    congrArg WithLp.ofLp (complexToRealEuclidean_mulVec L z)

/-- In real coordinates, multiplication by `i` is the standard complex structure `J`. -/
theorem complexToRealPi_I_smul (z : ι → ℂ) :
    complexToRealPi ι (Complex.I • z) = Matrix.J ι ℝ *ᵥ complexToRealPi ι z := by
  ext (i | i) <;> simp [Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]

/-- The standard symplectic form `Im ⟪z, w⟫` of `ℂⁿ` is `J a ⬝ᵥ b` in the real coordinates
`a`, `b` of `z`, `w`. -/
theorem im_star_dotProduct_eq_J_mulVec_dotProduct (z w : ι → ℂ) :
    (star z ⬝ᵥ w).im = Matrix.J ι ℝ *ᵥ complexToRealPi ι z ⬝ᵥ complexToRealPi ι w := by
  rw [← complexToRealPi_I_smul, complexToRealPi_dotProduct_complexToRealPi, star_smul,
    smul_dotProduct]
  simp

end TauCeti
