/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.PointsSubgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

/-!
# Orthogonal and symplectic matrices as the matrices preserving a constant form

For a square matrix `C` over a commutative semiring, `TauCeti.ConstantForm.pointsSubgroup C` is the
group of invertible matrices `g` with `g C gᵀ = C`. For the identity matrix it is the orthogonal
group, and for the standard alternating matrix `Jₘ` over a commutative ring it is the symplectic
group.

## Main results

* `TauCeti.ConstantForm.pointsSubgroup_one`: the matrices preserving the identity matrix are the
  orthogonal matrices.
* `TauCeti.ConstantForm.pointsSubgroup_JFin`: the matrices preserving `Jₘ` are the symplectic
  matrices.
-/

public section

namespace TauCeti.ConstantForm

/-- The matrices preserving the identity matrix are the orthogonal matrices. -/
theorem pointsSubgroup_one (A : Type*) [CommSemiring A] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    pointsSubgroup (1 : Matrix ι ι A) = GLOrthogonal ι A := by
  ext g
  rw [GLOrthogonal.mem_iff', mem_pointsSubgroup_iff, Matrix.mul_one]

/-- The matrices preserving the standard alternating form are the symplectic matrices. -/
theorem pointsSubgroup_JFin (A : Type*) [CommRing A] (m : ℕ) :
    pointsSubgroup (JFin m A) = GLSymplecticFin m A := by
  ext g
  rw [mem_pointsSubgroup_iff, GLSymplecticFin.mem_iff]

end TauCeti.ConstantForm
