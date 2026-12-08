/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting

/-!
# The frames of an isotropic splitting, scaled by an invertible matrix

Let `D = (k, l, ι)` be an isotropic splitting of a hermitian Gram matrix `B` on `n` over `B₀` on
`n₀` along `p` (`TauCeti.IsotropicSplitting`), over a commutative ring with involution. Its columns
`(l, k, ι)`, side by side, have the Gram matrix `diag((0 1; 1 0), B₀)`
(`TauCeti.IsotropicSplitting.conjTranspose_fromCols_mul_mul_fromCols`). For `t ∈ GL_p(R)`, the
block-diagonal matrix `diag((t⁻¹)*, t, 1)` (`TauCeti.IsotropicSplitting.frameScaling`) scales these
columns as the Levi element `m(t, 1)` does, and keeps their Gram matrix; so does any matrix that
preserves `B` (`TauCeti.IsotropicSplitting.conjTranspose_mul_mul_frameScaling`).

## Main results

* `TauCeti.IsotropicSplitting.frameScaling` and `frameScaling_def`: the matrix `diag((t⁻¹)*, t, 1)`.
* `TauCeti.IsotropicSplitting.conjTranspose_mul_mul_frameScaling`: for `g` preserving `B`, the
  columns `g (l, k, ι) diag((t⁻¹)*, t, 1)` have the Gram matrix `diag((0 1; 1 0), B₀)`.
* `TauCeti.IsotropicSplitting.conjTranspose_mul_fromBlocks_mul_mul_fromBlocks`: columns with Gram
  matrix `diag(J, B₀)`, multiplied on the right by `diag(x, 1)` with `xᴴ J x = S`, have the Gram
  matrix `diag(S, B₀)`.
* `LieAlgebra.Orthogonal.JD_map`: a ring homomorphism maps `(0 1; 1 0)` to `(0 1; 1 0)`.

## Attribution

The Gram computations are the ring-level part of `New.Space.Splitting.gram_frameAt` in
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0; descended from https://github.com/lsernau/grh-lean), stated here for an
isotropic splitting over any commutative ring with involution.
-/

public section

open Matrix LieAlgebra.Orthogonal

/-- A ring homomorphism maps the matrix `(0 1; 1 0)` on `l ⊕ l` to the same matrix. -/
@[simp]
theorem LieAlgebra.Orthogonal.JD_map {l R S : Type*} [DecidableEq l] [CommRing R] [CommRing S]
    (f : R →+* S) : (JD l R).map f = JD l S := by
  simp [JD, fromBlocks_map]

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p] [DecidableEq n₀] [DecidableEq p]
  {B : Matrix n n R} {B₀ : Matrix n₀ n₀ R}

/-- The Gram matrix of the columns `(l, k, ι)` of a splitting of `B` over `B₀` is
`diag((0 1; 1 0), B₀)`. -/
theorem conjTranspose_fromCols_mul_mul_fromCols (D : IsotropicSplitting B B₀ p) :
    (fromCols (fromCols D.l D.k) D.ι)ᴴ * B * fromCols (fromCols D.l D.k) D.ι =
      fromBlocks (JD p R) 0 0 B₀ := by
  simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, conjTranspose_l_mul,
    conjTranspose_k_mul, conjTranspose_ι_mul, mul_fromCols, kCoord_mul_l, lCoord_mul_l,
    Matrix.mul_assoc, ιCoord_mul_l, Matrix.mul_zero, kCoord_mul_k, lCoord_mul_k, ιCoord_mul_k,
    fromCols_fromRows_eq_fromBlocks, kCoord_mul_ι, lCoord_mul_ι, fromRows_zero, ιCoord_mul_ι,
    Matrix.mul_one]
  ext ((i | i) | i) ((j | j) | j) <;> simp [JD]

variable (n₀) in
/-- The block-diagonal matrix `diag((t⁻¹)*, t, 1)`, which scales the columns `(l, k, ι)` of a
splitting as the Levi element of `(t, 1)` does. -/
def frameScaling (t : GL p R) : Matrix ((p ⊕ p) ⊕ n₀) ((p ⊕ p) ⊕ n₀) R :=
  fromBlocks (fromBlocks (↑t⁻¹ : Matrix p p R)ᴴ 0 0 (t : Matrix p p R)) 0 0 1

omit [Fintype n₀] in
variable (n₀) in
/-- The matrix `frameScaling n₀ t` is `diag((t⁻¹)*, t, 1)`. -/
theorem frameScaling_def (t : GL p R) :
    frameScaling n₀ t =
      fromBlocks (fromBlocks (↑t⁻¹ : Matrix p p R)ᴴ 0 0 (t : Matrix p p R)) 0 0 1 :=
  (rfl)

omit [Fintype n₀] in
@[simp]
theorem frameScaling_one : frameScaling n₀ (1 : GL p R) = 1 := by
  simp [frameScaling_def]

/-- Scaling the columns `(l, k, ι)` by `diag((t⁻¹)*, t, 1)` keeps the Gram matrix
`diag((0 1; 1 0), B₀)`. -/
theorem conjTranspose_frameScaling_mul_mul_frameScaling (t : GL p R) (B₀ : Matrix n₀ n₀ R) :
    (frameScaling n₀ t)ᴴ * fromBlocks (JD p R) 0 0 B₀ * frameScaling n₀ t =
      fromBlocks (JD p R) 0 0 B₀ := by
  have h₁ : (t : Matrix p p R)ᴴ * (t : Matrix p p R)⁻¹ᴴ = 1 := by
    rw [← conjTranspose_mul, ← Matrix.coe_units_inv, Units.inv_mul, conjTranspose_one]
  simp [frameScaling_def, JD, fromBlocks_conjTranspose, fromBlocks_multiply, h₁]

/-- If `g` preserves `B`, the columns `(l, k, ι)` of a splitting of `B` over `B₀`, moved by `g` and
scaled by `diag((t⁻¹)*, t, 1)`, have the Gram matrix `diag((0 1; 1 0), B₀)`. -/
theorem conjTranspose_mul_mul_frameScaling (D : IsotropicSplitting B B₀ p) {g : Matrix n n R}
    (hg : gᴴ * B * g = B) (t : GL p R) :
    (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t)ᴴ * B *
        (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t) =
      fromBlocks (JD p R) 0 0 B₀ := by
  have h : (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t)ᴴ * B *
        (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t) =
      (frameScaling n₀ t)ᴴ * ((fromCols (fromCols D.l D.k) D.ι)ᴴ * (gᴴ * B * g) *
        fromCols (fromCols D.l D.k) D.ι) * frameScaling n₀ t := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, hg, conjTranspose_fromCols_mul_mul_fromCols,
    conjTranspose_frameScaling_mul_mul_frameScaling]

omit [Fintype p] [DecidableEq p] in
/-- Columns `F` with the Gram matrix `diag(J, B₀)` for `B`, multiplied on the right by `diag(x, 1)`
for a matrix `x` with `xᴴ J x = S`, have the Gram matrix `diag(S, B₀)`. -/
theorem conjTranspose_mul_fromBlocks_mul_mul_fromBlocks {q : Type*} [Fintype q]
    {F : Matrix n (q ⊕ n₀) R} {J S x : Matrix q q R}
    (hF : Fᴴ * B * F = fromBlocks J 0 0 B₀) (hx : xᴴ * J * x = S) :
    (F * fromBlocks x 0 0 (1 : Matrix n₀ n₀ R))ᴴ * B * (F * fromBlocks x 0 0 1) =
      fromBlocks S 0 0 B₀ := by
  have h : (F * fromBlocks x 0 0 (1 : Matrix n₀ n₀ R))ᴴ * B * (F * fromBlocks x 0 0 1) =
      (fromBlocks x 0 0 (1 : Matrix n₀ n₀ R))ᴴ * (Fᴴ * B * F) * fromBlocks x 0 0 1 := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, hF, fromBlocks_conjTranspose]
  simp [fromBlocks_multiply, hx]

end TauCeti.IsotropicSplitting
