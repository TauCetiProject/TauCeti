/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group

/-!
# The matrix of an isometry of a lattice in a coordinate space

A lattice in the coordinate space `ι → ℚ` has self-isometries that are rational linear maps of
that space, so each of them has a matrix in the standard basis. This file records that matrix as
an injective monoid homomorphism into the rational matrices. It is the form in which a product of
explicitly given isometries can be computed: the matrix of a product is the product of the
matrices.

This is not the matrix of `TauCeti.IntegralLattice.Isometry.toIsometryMatrices`, which is taken
in a basis of the lattice and is integral; the matrix in the standard coordinates is rational in
general.

## Main definitions

* `TauCeti.IntegralLattice.Isometry.toMatrix'`: the matrix of a self-isometry in the standard
  basis of `ι → ℚ`, as a monoid homomorphism.

## Main results

* `TauCeti.IntegralLattice.Isometry.toMatrix'_apply`: the entry in row `i` and column `j` is the
  coordinate `i` of the image of the basis vector `eⱼ`.
* `TauCeti.IntegralLattice.Isometry.toMatrix'_injective`: an isometry is determined by its
  matrix.
-/

public section

namespace TauCeti.IntegralLattice.Isometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : IntegralLattice (ι → ℚ)}

/-- **The matrix of a self-isometry of a lattice in `ι → ℚ`**, in the standard basis: the matrix
`LinearMap.toMatrix'` of its rational linear map. -/
def toMatrix' (L : IntegralLattice (ι → ℚ)) : Isometry L L →* Matrix ι ι ℚ where
  toFun g := LinearMap.toMatrix' ((g : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ)) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ))
  map_one' := by
    rw [← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun x ↦ one_apply x)
  map_mul' g h := by
    rw [← LinearMap.toMatrix'_comp]
    exact congrArg _ (LinearMap.ext fun x ↦ mul_apply g h x)

/-- The entry in row `i` and column `j` of the matrix of an isometry is the coordinate `i` of
the image of the basis vector `eⱼ`. -/
@[simp]
theorem toMatrix'_apply (g : Isometry L L) (i j : ι) :
    toMatrix' L g i j = g (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply _ i j

/-- The matrix of an isometry acts on a vector as the isometry does. -/
@[simp]
theorem toMatrix'_mulVec (g : Isometry L L) (x : ι → ℚ) : (toMatrix' L g).mulVec x = g x :=
  LinearMap.toMatrix'_mulVec _ x

/-- A self-isometry of a lattice in `ι → ℚ` is determined by its matrix. -/
theorem toMatrix'_injective (L : IntegralLattice (ι → ℚ)) : Function.Injective (toMatrix' L) :=
  fun g h hgh ↦ Isometry.ext fun x ↦ by
    rw [← toMatrix'_mulVec, hgh, toMatrix'_mulVec]

end TauCeti.IntegralLattice.Isometry
