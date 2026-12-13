/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# The Weyl point of `SL₂`

Over a commutative ring `R`, the matrix `w = [[0, -1], [1, 0]]`, the image of `ModularGroup.S`,
is a rational point of `SL₂`. It normalizes the diagonal torus, on which it acts by inversion, and
represents the nontrivial element of the Weyl group; conjugation by it exchanges the
upper-triangular and the lower-triangular Borel subgroups.

## Main declarations

* `TauCeti.SpecialLinear.weylPoint`: the rational point `[[0, -1], [1, 0]]` of `SL₂`.
* `TauCeti.SpecialLinear.pointsMulEquiv_mapValue_weylPoint`: extended to any commutative algebra,
  it is still the image of `ModularGroup.S`.
* `TauCeti.SpecialLinear.coe_pointsMulEquiv_mapValue_weylPoint`: its matrix.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.2.
-/

public section

open scoped MatrixGroups

namespace TauCeti.SpecialLinear

universe u w

variable (R : Type u) [CommRing R]

/-- The Weyl point of `SL₂`: the rational point with matrix `[[0, -1], [1, 0]]`, the image of
`ModularGroup.S`. It normalizes the diagonal torus and represents the nontrivial element of the
Weyl group. -/
noncomputable def weylPoint : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] R) :=
  (pointsMulEquiv (R := R) (A := R) 2).symm ((ModularGroup.S : SL(2, ℤ)) : SL(2, R))

/-- The matrix of the Weyl point is the image of `ModularGroup.S`. -/
@[simp]
theorem pointsMulEquiv_weylPoint :
    pointsMulEquiv (R := R) (A := R) 2 (weylPoint R) = ((ModularGroup.S : SL(2, ℤ)) : SL(2, R)) :=
  MulEquiv.apply_symm_apply _ _

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The Weyl point, extended to a commutative algebra, is the image of `ModularGroup.S` there. -/
theorem pointsMulEquiv_mapValue_weylPoint :
    pointsMulEquiv (R := R) (A := A) 2
        (AlgHom.mapValue (H := coordinateHopfAlgebra R 2) (Algebra.ofId R A) (weylPoint R)) =
      ((ModularGroup.S : SL(2, ℤ)) : SL(2, A)) := by
  rw [pointsMulEquiv_mapValue, pointsMulEquiv_weylPoint,
    Matrix.SpecialLinearGroup.map_intCast_coe]

/-- The matrix of the Weyl point, extended to a commutative algebra, is `[[0, -1], [1, 0]]`. -/
theorem coe_pointsMulEquiv_mapValue_weylPoint :
    (pointsMulEquiv (R := R) (A := A) 2
        (AlgHom.mapValue (H := coordinateHopfAlgebra R 2) (Algebra.ofId R A) (weylPoint R)) :
      Matrix (Fin 2) (Fin 2) A) = !![0, -1; 1, 0] := by
  rw [pointsMulEquiv_mapValue_weylPoint, Matrix.SpecialLinearGroup.coe_modularGroup_S]

end TauCeti.SpecialLinear
