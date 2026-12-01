/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Hermitian invariance of the Weyl Gram matrix

The integral Gram matrix of the bideterminant Weyl module relates the Schur matrix of a
rectangular matrix to that of its conjugate transpose. In particular, unitary matrices
act by isometries of the Gram pairing, even after an integer determinant twist.

The Hermitian adjoint formula is the full-diagram version of
`New.GL.schur_conjTranspose_weylGram_schur` in `Lib/GLn/SchurModule/SchurNorm.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
Here full-height columns are retained in the shape, rather than separated as a
power of the determinant. The bilinear contravariance used here is the Weyl-module
contravariance of Jantzen, *Representations of Algebraic Groups*, II.8.17.
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] [StarRing R] {N N' : ℕ} (μ : YoungDiagram)

/-- Compressing the Gram pairing by two rectangular Schur matrices amounts to applying
    the Schur matrix of the conjugate-transpose product to its second argument. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix_mul (w z : Matrix (Fin N') (Fin N) R) :
    (schurMatrix μ w)ᴴ * gramMatrix R N' μ * schurMatrix μ z =
      gramMatrix R N μ * schurMatrix μ (wᴴ * z) := by
  have hw : wᴴᵀ = w.map (starRingEnd R) := conjTranspose_transpose w
  have hS : (schurMatrix μ w)ᴴᵀ = (schurMatrix μ w).map (starRingEnd R) :=
    conjTranspose_transpose (schurMatrix μ w)
  rw [schurMatrix_mul, ← Matrix.mul_assoc, gramMatrix_mul_schurMatrix, hw, schurMatrix_map,
    ← hS, transpose_transpose]

/-- The Schur matrix of a unitary matrix preserves the Weyl Gram matrix. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup
    {u : Matrix (Fin N) (Fin N) R} (hu : u ∈ unitaryGroup (Fin N) R) :
    (schurMatrix μ u)ᴴ * gramMatrix R N μ * schurMatrix μ u = gramMatrix R N μ := by
  classical
  rw [conjTranspose_schurMatrix_mul_gramMatrix_mul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.mp hu, schurMatrix_one, mul_one]

/-- A determinant twist by any integer power still preserves the Gram matrix at a unitary
    matrix: the determinant and all its powers have unitary scalar action. -/
theorem conjTranspose_schurRep_mul_gramMatrix_mul_of_mem_unitaryGroup
    [DecidableEq (BoundedSSYT N μ)] (e : ℤ) {u : GL (Fin N) R}
    (hu : (u : Matrix _ _ R) ∈ unitaryGroup (Fin N) R) :
    let A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R := ↑(schurRep μ e u)
    Aᴴ * gramMatrix R N μ * A = gramMatrix R N μ := by
  let d : unitary R := ⟨_, det_of_mem_unitary hu⟩
  have hd : Unitary.toUnits d = GeneralLinearGroup.det u := Units.ext rfl
  have he : (↑(GeneralLinearGroup.det u ^ e) : R) * star ↑(GeneralLinearGroup.det u ^ e) = 1 := by
    simpa only [← hd, ← map_zpow, Unitary.val_toUnits_apply, Unitary.coe_star] using
      Unitary.coe_mul_star_self (d ^ e)
  dsimp only
  simp only [coe_schurRep_apply, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup μ hu]
  rw [he, one_smul]

/-- The Hermitian pairing of two coefficient vectors is unchanged under a common
    determinant-twisted unitary action. -/
theorem star_dotProduct_gramMatrix_mulVec_schurRep_of_mem_unitaryGroup
    [DecidableEq (BoundedSSYT N μ)] (e : ℤ) {u : GL (Fin N) R}
    (hu : (u : Matrix _ _ R) ∈ unitaryGroup (Fin N) R) (v w : BoundedSSYT N μ → R) :
    let A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R := ↑(schurRep μ e u)
    star (A *ᵥ v) ⬝ᵥ (gramMatrix R N μ *ᵥ (A *ᵥ w)) = star v ⬝ᵥ (gramMatrix R N μ *ᵥ w) := by
  dsimp only
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec,
    conjTranspose_schurRep_mul_gramMatrix_mul_of_mem_unitaryGroup μ e hu]

end TauCeti.DualWeylModule
