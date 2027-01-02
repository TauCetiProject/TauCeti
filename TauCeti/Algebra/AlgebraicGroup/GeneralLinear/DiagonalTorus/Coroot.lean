/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Over
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points

/-!
# The coroots of the diagonal torus of the general linear group

The cocharacter of the diagonal torus of `GL_n` given by a coweight `y : ℤⁿ` is
`t ↦ diag(t ^ y_1, …, t ^ y_n)`. In particular, the coroot `e_i - e_j` sends `c` to the diagonal
matrix with `c` at `i`, `c⁻¹` at `j` and `1` elsewhere.

## Main results

* `TauCeti.GeneralLinear.cocharacter_splitMaximalTorus`: the cocharacter of a coweight of `GL_n`.
* `TauCeti.GeneralLinear.corootPoints_splitMaximalTorus`: the coroots of `GL_n` on points.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.16.
-/

public section

universe u v

namespace TauCeti.GeneralLinear

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The cocharacter of the diagonal torus given by a coweight `y` of `GL_n` has the weights `y`. -/
@[simp]
theorem cocharacter_splitMaximalTorus (y : ULift.{u} (Fin n) → ℤ) :
    (splitMaximalTorus R n).cocharacter (diagonalRootDatum.{u} n) y =
      weightCocharacter fun k ↦ y (ULift.up k) := by
  rw [SplitMaximalTorus.cocharacter_def, splitMaximalTorus_coordinateMap,
    cocharacter_diagonalTorusCoordinateMap]
  congr 1
  funext k
  rw [← SplitTorus.cocharEquiv_apply, diagonalRootDatum_toLinearMap,
    SplitTorus.cocharEquiv_coweightCocharacter_dotPairing]

/-- The coroot `e_i - e_j` of `GL_n` sends `c` to the diagonal matrix with `c` at `i`, `c⁻¹` at `j`
and `1` elsewhere. -/
@[simp]
theorem corootPoints_splitMaximalTorus {A : Type v} [CommRing A] [Algebra R A]
    (p : DiagonalRootIndex.{u} n) (c : Aˣ) :
    (splitMaximalTorus R n).corootPoints (diagonalRootDatum.{u} n) p c =
      diagonalPoint fun k ↦ c ^ diagonalCoroot.{u} p.val.1.down p.val.2.down (ULift.up k) := by
  apply (pointsMulEquiv (R := R) (A := A) n).injective
  rw [SplitMaximalTorus.corootPoints_def, cocharacter_splitMaximalTorus,
    pointsMulEquiv_pointsHom_weightCocharacter, pointsMulEquiv_diagonalPoint,
    diagonalRootDatum_coroot]
  exact congrArg _ (funext fun k ↦ weightDiagonalUnits_apply _ c k)

end TauCeti.GeneralLinear
