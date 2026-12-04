/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.Matrix.Polar

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The unitary polar factor of a matrix as a linear map

An invertible matrix `A` has two polar factors: the unitary factor `Units.polarUnitary A` of the
unit `A` of the star-ordered algebra `Matrix n n 𝕜`, defined through the continuous functional
calculus, and the canonical polar factor `LinearMap.polarFactor` of the linear map
`Matrix.toEuclideanLin A` on `EuclideanSpace 𝕜 n`, defined through the finite-dimensional modulus.
They agree: the matrix of the canonical polar factor is unitary, and it multiplies the positive
matrix of the modulus to `A`, so the uniqueness of the right polar decomposition identifies it
with `Units.polarUnitary A`.
-/

public section

open scoped MatrixOrder ComplexOrder

namespace Matrix.GeneralLinearGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The unitary polar factor of an invertible matrix acts on `EuclideanSpace 𝕜 n` as the
canonical polar factor of the matrix. -/
theorem toEuclideanLin_polarUnitary (A : GL n 𝕜) :
    toEuclideanLin (A.polarUnitary : Matrix n n 𝕜) =
      (toEuclideanLin (A : Matrix n n 𝕜)).polarFactor := by
  set L := toEuclideanLin (A : Matrix n n 𝕜)
  have hL : Function.Bijective L := by
    rw [← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det, LinearMap.det_toLpLin]
    exact (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
  obtain ⟨W, hW⟩ := LinearMap.exists_linearIsometryEquiv_eq_polarFactor_iff.2 hL
  have hU : toEuclideanLin (UnitaryGroup.ofLinearIsometryEquiv W : Matrix n n 𝕜) =
      L.polarFactor := by
    rw [← hW]
    ext x : 1
    simp [toLpLin_apply]
  have hQ : 0 ≤ toEuclideanLin.symm L.operatorAbs := by
    rw [nonneg_iff_posSemidef, ← isPositive_toEuclideanLin_iff, LinearEquiv.apply_symm_apply]
    exact L.isPositive_operatorAbs
  have hUQ : UnitaryGroup.ofLinearIsometryEquiv W * toEuclideanLin.symm L.operatorAbs =
      (A : Matrix n n 𝕜) := by
    apply toEuclideanLin.injective
    simp [toEuclideanLin, L, hU]
  rw [Units.polarUnitary_eq_of_mul_eq' A hQ hUQ, hU]

end Matrix.GeneralLinearGroup
