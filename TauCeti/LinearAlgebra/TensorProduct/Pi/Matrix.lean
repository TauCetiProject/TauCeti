/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Tensor products of matrix maps in finite product coordinates

Under `TensorProduct.piLeft`, tensoring a matrix map with a module replaces each
product in the matrix-vector formula by a scalar action on the tensor product.
-/

public section

open TensorProduct

variable {A R M : Type*} [CommSemiring A] [CommSemiring R] [Algebra A R]
  [AddCommMonoid M] [Module A M] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- In finite product coordinates, a tensorized matrix acts by the same row sums,
with scalar multiplication in place of multiplication. -/
theorem Matrix.piLeft_rTensor_mulVecLin (P : Matrix κ ι R) (z : (ι → R) ⊗[A] M) (i : κ) :
    piLeft A M (fun _ : κ ↦ R) ((P.mulVecLin.restrictScalars A).rTensor M z) i =
      ∑ j, P i j • piLeft A M (fun _ : ι ↦ R) z j := by
  induction z with
  | tmul x m =>
    simp only [LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
      piLeft_tmul, Matrix.mulVec, dotProduct, sum_tmul, smul_tmul', smul_eq_mul]
  | add _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]
