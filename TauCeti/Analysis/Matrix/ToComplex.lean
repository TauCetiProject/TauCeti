/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Entrywise embedding of matrices into complex matrices

`Matrix.toComplex` applies `TauCeti.toComplexStarAlgHom` to each entry of a matrix over an
`RCLike` field. It preserves Hermitian symmetry and positive definiteness on arbitrary index sets.
-/

public section

noncomputable section

open Complex TauCeti
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} {m l : Type*}

/-- The entrywise embedding `z ↦ Re z + i Im z` of matrices over `𝕜` into complex matrices: the
inclusion for `𝕜 = ℝ` and the identity for `𝕜 = ℂ`. -/
def toComplex (X : Matrix m n 𝕜) : Matrix m n ℂ :=
  X.map (toComplexStarAlgHom 𝕜)

/-- The entries of `Matrix.toComplex X` are `Re X i j + i Im X i j`. -/
@[simp]
theorem toComplex_apply (X : Matrix m n 𝕜) (i : m) (j : n) :
    toComplex X i j = (RCLike.re (X i j) : ℂ) + (RCLike.im (X i j) : ℂ) * I := by
  rw [toComplex, map_apply, toComplexStarAlgHom_apply]

/-- The embedding of the zero matrix is zero. -/
@[simp]
theorem toComplex_zero : toComplex (0 : Matrix m n 𝕜) = 0 :=
  Matrix.map_zero _ (map_zero _)

/-- The embedding preserves addition. -/
@[simp]
theorem toComplex_add (X Y : Matrix m n 𝕜) :
    (X + Y).toComplex = X.toComplex + Y.toComplex :=
  Matrix.map_add _ (map_add _) X Y

/-- The embedding preserves subtraction. -/
@[simp]
theorem toComplex_sub (X Y : Matrix m n 𝕜) :
    (X - Y).toComplex = X.toComplex - Y.toComplex :=
  Matrix.map_sub _ (map_sub _) X Y

/-- The embedding preserves negation. -/
@[simp]
theorem toComplex_neg (X : Matrix m n 𝕜) : (-X).toComplex = -X.toComplex :=
  Matrix.map_neg _ (map_neg _) X

/-- The embedding preserves multiplication by real scalars. -/
@[simp]
theorem toComplex_smul (r : ℝ) (X : Matrix m n 𝕜) :
    (r • X).toComplex = (r : ℂ) • X.toComplex := by
  ext i j
  simp only [Matrix.toComplex, map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Complex.real_smul]
  exact (toComplexStarAlgHom 𝕜).toAlgHom.toLinearMap.map_smul r (X i j)

/-- The embedding preserves the identity matrix. -/
@[simp]
theorem toComplex_one [DecidableEq n] : (1 : Matrix n n 𝕜).toComplex = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The entrywise embedding is injective. -/
theorem toComplex_injective : Function.Injective (toComplex : Matrix m n 𝕜 → _) :=
  Matrix.map_injective (isometry_toComplexStarAlgHom 𝕜).injective

/-- The embedding commutes with the conjugate transpose. -/
theorem conjTranspose_toComplex (X : Matrix m n 𝕜) : (toComplex X)ᴴ = toComplex Xᴴ :=
  (conjTranspose_map _ fun a ↦ map_star (toComplexStarAlgHom 𝕜) a).symm

/-- The embedding is multiplicative. -/
theorem toComplex_mul [Fintype n] (X : Matrix m n 𝕜) (Y : Matrix n l 𝕜) :
    toComplex (X * Y) = toComplex X * toComplex Y :=
  Matrix.map_mul

/-- The determinant of the embedded matrix is the embedded determinant. -/
theorem det_toComplex [Fintype n] [DecidableEq n] (X : Matrix n n 𝕜) :
    (toComplex X).det = toComplexStarAlgHom 𝕜 X.det :=
  ((toComplexStarAlgHom 𝕜).toRingHom.map_det X).symm

/-- The embedding of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.toComplex {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    X.toComplex.IsHermitian := by
  rw [IsHermitian, conjTranspose_toComplex, hX.eq]

/-- The entrywise embedding preserves positive definiteness. -/
theorem PosDef.toComplex {X : Matrix n n 𝕜} (hX : X.PosDef) : X.toComplex.PosDef := by
  classical
  refine posDef_iff_submatrix_finset.mpr fun s ↦ ?_
  have hA := posDef_iff_submatrix_finset.mp hX s
  set A := X.submatrix (fun i : s ↦ i.val) (fun i : s ↦ i.val)
  have hR : (CFC.sqrt A).IsHermitian := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hfactor : A.toComplex = (CFC.sqrt A).toComplexᴴ * (CFC.sqrt A).toComplex := by
    rw [conjTranspose_toComplex, hR.eq, ← toComplex_mul,
      CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  suffices A.toComplex.PosDef by simpa only [Matrix.toComplex, submatrix_map] using this
  rw [hfactor]
  refine PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ?_)
  rw [isUnit_iff_isUnit_det, det_toComplex]
  exact hA.isUnit_det_sqrt.map _

end Matrix
