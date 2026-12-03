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

Conversely, a real `(n ⊕ n) × (n ⊕ n)` matrix `P` acts on `ℂⁿ` as the real-linear map
`Matrix.realCoordLin P` whose matrix in these coordinates is `P`; for the realification of a
complex matrix `W` this is multiplication by `W` (`Matrix.realCoordLin_realify`).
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

namespace Matrix

open TauCeti

/-! ### Real matrices acting on `ℂⁿ` in real coordinates -/

variable {n : Type*} [Fintype n]

/-- The real-linear map of `ℂⁿ` whose matrix in the real coordinates `(Re z, Im z)` of
`TauCeti.complexToRealPi` is `P`, that is, in the real basis `(e, i e)` of the standard basis `e`.
In these coordinates a complex matrix `W` has the matrix `W.realify`
(`Matrix.realCoordLin_realify`), and `Im ⟪·, ·⟫` has the matrix `-Matrix.J`. -/
noncomputable def realCoordLin (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n :=
  (WithLp.linearEquiv 2 ℝ (n → ℂ)).symm.toLinearMap ∘ₗ (complexToRealPi n).symm.toLinearMap ∘ₗ
    P.mulVecLin ∘ₗ (complexToRealPi n).toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (n → ℂ)).toLinearMap

theorem realCoordLin_apply (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (v : EuclideanSpace ℂ n) :
    realCoordLin P v =
      WithLp.toLp 2 ((complexToRealPi n).symm (P *ᵥ complexToRealPi n (WithLp.ofLp v))) :=
  (rfl)

/-- In real coordinates, `Matrix.realCoordLin P` is multiplication by `P`. -/
@[simp]
theorem complexToRealPi_realCoordLin (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (v : EuclideanSpace ℂ n) :
    complexToRealPi n (WithLp.ofLp (realCoordLin P v)) =
      P *ᵥ complexToRealPi n (WithLp.ofLp v) := by
  simp [realCoordLin_apply]

theorem realCoordLin_mul (P Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    realCoordLin (P * Q) = realCoordLin P ∘ₗ realCoordLin Q := by
  ext v : 1
  simp [realCoordLin_apply, mulVec_mulVec]

/-- On the realification of a complex matrix `W`, `Matrix.realCoordLin` is multiplication by
`W`. -/
@[simp]
theorem realCoordLin_realify (W : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    realCoordLin W.realify v = WithLp.toLp 2 (W *ᵥ WithLp.ofLp v) := by
  simp [realCoordLin_apply, ← complexToRealPi_mulVec]

@[simp]
theorem realCoordLin_one [DecidableEq n] :
    realCoordLin (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = LinearMap.id := by
  ext v : 1
  simp [realCoordLin_apply]

/-- An invertible real matrix acts injectively on `ℂⁿ`. -/
theorem realCoordLin_injective [DecidableEq n] {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hP : IsUnit P) :
    Function.Injective (realCoordLin P) := by
  intro v w h
  have h' := congrArg (fun u ↦ complexToRealPi n (WithLp.ofLp u)) h
  simp only [complexToRealPi_realCoordLin] at h'
  exact WithLp.ofLp_injective 2 ((complexToRealPi n).injective
    (mulVec_injective_iff_isUnit.2 hP h'))

end Matrix
