/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The conjugate-linear map of a matrix on Euclidean space

A matrix `F` gives the conjugate-linear map `x ↦ F (conj x)` between Euclidean spaces, where `conj`
conjugates each coordinate. The composite of the maps of `F` and `G` is the linear map of
`F * G.map star`.

## Main declarations

* `Matrix.toEuclideanConjLin`: the conjugate-linear map `x ↦ F (conj x)`, linear in `F` by
  `Matrix.toEuclideanConjLin_add` and `Matrix.toEuclideanConjLin_smul`.
* `Matrix.toEuclideanConjLin_toEuclideanConjLin`: the composite of two such maps.
-/

public section

noncomputable section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {l m n : Type*} [Fintype n] [DecidableEq n]

/-- The conjugate-linear map `x ↦ F (conj x)` of a matrix `F`, where `conj` conjugates each
coordinate. -/
def toEuclideanConjLin (F : Matrix m n 𝕜) : EuclideanSpace 𝕜 n →ₗ⋆[𝕜] EuclideanSpace 𝕜 m :=
  (toEuclideanLin F).comp (EuclideanSpace.basisFun n 𝕜).conjugation.toLinearEquiv.toLinearMap

/-- The conjugate-linear map of `F` conjugates the coordinates and then applies `F`. -/
@[simp] theorem toEuclideanConjLin_apply (F : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    F.toEuclideanConjLin x =
      toEuclideanLin F ((EuclideanSpace.basisFun n 𝕜).conjugation x) := (rfl)

/-- The conjugate-linear map of the zero matrix is zero. -/
@[simp] theorem toEuclideanConjLin_zero : (0 : Matrix m n 𝕜).toEuclideanConjLin = 0 := by
  ext1 x
  rw [toEuclideanConjLin_apply, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- The conjugate-linear map of a sum is the sum of the conjugate-linear maps. -/
@[simp] theorem toEuclideanConjLin_add (F G : Matrix m n 𝕜) :
    (F + G).toEuclideanConjLin = F.toEuclideanConjLin + G.toEuclideanConjLin := by
  ext1 x
  simp only [toEuclideanConjLin_apply, map_add, LinearMap.add_apply]

/-- The conjugate-linear map of `F` is linear in `F`. -/
@[simp] theorem toEuclideanConjLin_smul (r : 𝕜) (F : Matrix m n 𝕜) :
    (r • F).toEuclideanConjLin = r • F.toEuclideanConjLin := by
  ext1 x
  simp only [toEuclideanConjLin_apply, map_smul, LinearMap.smul_apply]

/-- On a coordinate vector the conjugate-linear map of `F` agrees with `F`. -/
@[simp↓] theorem toEuclideanConjLin_single_one (F : Matrix m n 𝕜) (i : n) :
    F.toEuclideanConjLin (EuclideanSpace.single i 1) =
      toEuclideanLin F (EuclideanSpace.single i 1) := by
  rw [toEuclideanConjLin_apply, ← EuclideanSpace.basisFun_apply, OrthonormalBasis.conjugation_basis]

/-- The composite of the conjugate-linear maps of `F` and `G` is the linear map of
`F * G.map star`. -/
@[simp↓] theorem toEuclideanConjLin_toEuclideanConjLin [Fintype m] [DecidableEq m]
    (F : Matrix l m 𝕜) (G : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    F.toEuclideanConjLin (G.toEuclideanConjLin x) = toEuclideanLin (F * G.map star) x := by
  ext i
  simp only [toEuclideanConjLin_apply, toLpLin_apply, mulVec, dotProduct,
    EuclideanSpace.basisFun_conjugation_apply, star_sum, star_mul', star_star, Finset.mul_sum,
    Finset.sum_mul, Matrix.mul_apply, Matrix.map_apply, mul_assoc]
  exact Finset.sum_comm

end Matrix
