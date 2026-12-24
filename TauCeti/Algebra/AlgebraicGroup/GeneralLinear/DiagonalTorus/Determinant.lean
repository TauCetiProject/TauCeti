/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic

/-!
# The determinant on the diagonal torus of `GL_N`

The determinant is a character of `GL_N`, presented by the group-like element
`TauCeti.GeneralLinear.determinantGroupLike` of the coordinate Hopf algebra. This file computes its
restriction to the diagonal torus: it is the product of the coordinate characters, for every `N`
and over every commutative ring.

## Main results

* `TauCeti.GeneralLinear.diagonalTorusCoordinateMap_determinantGroupLike`: the determinant
  restricts to the product of the coordinate characters.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {N : ℕ}

/-- The determinant of `GL_N` restricts to the product of the coordinate characters on the diagonal
torus: `det (diag (t₀, …, tₙ₋₁)) = t₀ ⋯ tₙ₋₁`. -/
-- Not `@[simp]`: `determinantGroupLike_val` already simplifies the left-hand side.
theorem diagonalTorusCoordinateMap_determinantGroupLike :
    (diagonalTorusCoordinateMap (R := R) (N := N)).hom
        (determinantGroupLike R N : coordinateHopfAlgebra R N) =
      MonoidAlgebra.single
        (∏ i : Fin N, Multiplicative.ofAdd (Finsupp.single (ULift.up.{u} i) (1 : ℤ))) 1 := by
  have h : (genericMatrix R N).map (diagonalTorusCoordinateMap (R := R) (N := N)).hom =
      Matrix.diagonal fun i ↦ MonoidAlgebra.of R _
        (Multiplicative.ofAdd (Finsupp.single (ULift.up.{u} i) (1 : ℤ))) := by
    ext1 i j
    rw [Matrix.map_apply, genericMatrix_apply, diagonalTorusCoordinateMap_X,
      Matrix.diagonal_apply, MonoidAlgebra.of_apply]
  rw [← BialgHom.val_mapGroupLike, val_mapGroupLike_determinantGroupLike, h, Matrix.det_diagonal,
    ← map_prod, MonoidAlgebra.of_apply]

end TauCeti.GeneralLinear
