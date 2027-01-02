/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal change of basis

The conjugate transpose of the change-of-basis matrix between two orthonormal bases is the
change-of-basis matrix in the other direction (`OrthonormalBasis.conjTranspose_toMatrix`). Hence
the matrix of `A.toEuclideanLin` in orthonormal bases with change-of-basis matrices `U` and `V`
from the standard bases is `Uᴴ * A * V` (`Matrix.conjTranspose_toMatrix_mul_mul_toMatrix`).
-/

public section

open scoped Matrix

namespace OrthonormalBasis

/-- The conjugate transpose of the change-of-basis matrix between two orthonormal bases is the
change-of-basis matrix in the other direction. The index types may differ. -/
theorem conjTranspose_toMatrix {𝕜 M ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι 𝕜 M)
    (c : OrthonormalBasis κ 𝕜 M) :
    (b.toBasis.toMatrix c.toBasis)ᴴ = c.toBasis.toMatrix b.toBasis := by
  ext i j
  simp [Module.Basis.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

end OrthonormalBasis

namespace Matrix

/-- The matrix of `A.toEuclideanLin` in orthonormal bases `e` and `f` is `Uᴴ * A * V`, where the
columns of `U` are the vectors of `f` and those of `V` are the vectors of `e`. For `e = f` this is
the conjugate of `A` by a unitary matrix. -/
theorem conjTranspose_toMatrix_mul_mul_toMatrix {𝕜 ι κ ι' κ' : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] (A : Matrix κ ι 𝕜)
    (e : OrthonormalBasis ι' 𝕜 (EuclideanSpace 𝕜 ι))
    (f : OrthonormalBasis κ' 𝕜 (EuclideanSpace 𝕜 κ)) :
    ((EuclideanSpace.basisFun κ 𝕜).toBasis.toMatrix f.toBasis)ᴴ * A *
        (EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix e.toBasis =
      LinearMap.toMatrix e.toBasis f.toBasis A.toEuclideanLin := by
  classical
  rw [OrthonormalBasis.conjTranspose_toMatrix,
    ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix e.toBasis
      (EuclideanSpace.basisFun ι 𝕜).toBasis f.toBasis (EuclideanSpace.basisFun κ 𝕜).toBasis,
    toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

end Matrix
