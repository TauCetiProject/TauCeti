/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight

/-!
# The restriction of the determinant to the diagonal torus of `GLₙ`

The determinant of `diag(t₀, …, tₙ₋₁)` is `t₀ ⋯ tₙ₋₁`. So the determinant of `GLₙ` restricts to the
character `(1, …, 1)` of the diagonal torus, the product of the coordinate characters.

## Main declarations

* `TauCeti.GeneralLinear.prod_ofAdd_single_eq_weightCharacter`: the product of the coordinate
  characters is the character `(1, …, 1)`.
* `TauCeti.GeneralLinear.diagonalTorusCoordinateMap_determinantGroupLike`: the determinant restricts
  to the character `(1, …, 1)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.
-/

public section

namespace TauCeti.GeneralLinear

universe u

/-- The product of the coordinate characters of the diagonal torus of `GLₙ` is the character with
exponent vector `(1, …, 1)`. -/
theorem prod_ofAdd_single_eq_weightCharacter (n : ℕ) :
    ∏ i : Fin n, Multiplicative.ofAdd (Finsupp.single (ULift.up.{u} i) (1 : ℤ)) =
      SplitTorus.weightCharacter fun _ ↦ 1 := by
  apply Multiplicative.toAdd.injective
  ext ⟨j⟩
  simp [toAdd_prod, Finsupp.single_apply]

/-- **The determinant of `GLₙ` restricts to the character `(1, …, 1)` of the diagonal torus.** -/
theorem diagonalTorusCoordinateMap_determinantGroupLike (R : Type u) [CommRing R] (n : ℕ) :
    ((diagonalTorusCoordinateMap (R := R) (N := n)).hom.mapGroupLike (determinantGroupLike R n) :
        MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) =
      MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ 1) 1 := by
  have h : (genericMatrix R n).map (diagonalTorusCoordinateMap (R := R) (N := n)).hom =
      Matrix.diagonal fun i ↦ MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1 := by
    ext i j : 1
    rw [Matrix.map_apply, genericMatrix_apply, Matrix.diagonal_apply]
    exact diagonalTorusCoordinateMap_X i j
  rw [val_mapGroupLike_determinantGroupLike, h, Matrix.det_diagonal,
    ← prod_ofAdd_single_eq_weightCharacter]
  simp only [← MonoidAlgebra.of_apply, map_prod]

end TauCeti.GeneralLinear
