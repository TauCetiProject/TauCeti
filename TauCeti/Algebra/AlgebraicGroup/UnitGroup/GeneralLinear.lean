/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Group
public import TauCeti.Algebra.Matrix.BaseChange

/-!
# `GLₙ` as the unit group of the matrix algebra

Two affine groups over a commutative ring `R` have the invertible `n × n` matrices over `S` as their
points over a commutative `R`-algebra `S`: the general linear group `GLₙ`, whose coordinate ring is
a localization of a polynomial ring at the determinant, and the affine group of units of the algebra
`Mₙ(R)`, whose points over `S` are the units of `Mₙ(R) ⊗[R] S`. This file identifies them, by the
isomorphism `Mₙ(R) ⊗[R] S ≅ Mₙ(S)`.

## Main declarations

* `TauCeti.UnitGroup.matrixUnitsMulEquiv`: the units of `Mₙ(R) ⊗[R] S` are `GL (Fin n) S`.
* `TauCeti.UnitGroup.coordinateHopfAlgebraMatrixIso`: the unit group of `Mₙ(R)` is `GLₙ`.
* `TauCeti.UnitGroup.matrixUnitsMulEquiv_comp_coordinateHopfAlgebraMatrixIso_hom`,
  `TauCeti.UnitGroup.pointsMulEquiv_comp_coordinateHopfAlgebraMatrixIso_inv`: this isomorphism
  preserves the invertible matrix of a point.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.a.
-/

public section

noncomputable section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.UnitGroup

section Units

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  (n : Type*) [Fintype n] [DecidableEq n]

/-- The units of `Mₙ(R) ⊗[R] S` are the invertible matrices over `S`. -/
def matrixUnitsMulEquiv : (Matrix n n R ⊗[R] S)ˣ ≃* (Matrix n n S)ˣ :=
  Units.mapEquiv ((Algebra.TensorProduct.comm R (Matrix n n R) S).toMulEquiv.trans
    (Algebra.matrixBaseChangeAlgEquiv R S n).toMulEquiv)

variable {R S n}

/-- The matrix of a unit of `Mₙ(R) ⊗[R] S`. -/
@[simp]
theorem coe_matrixUnitsMulEquiv (x : (Matrix n n R ⊗[R] S)ˣ) :
    (matrixUnitsMulEquiv R S n x : Matrix n n S) = Algebra.matrixBaseChangeAlgEquiv R S n
      (Algebra.TensorProduct.comm R (Matrix n n R) S (x : Matrix n n R ⊗[R] S)) :=
  (rfl)

/-- The identification of the units of `Mₙ(R) ⊗[R] S` with invertible matrices is natural in the
value algebra. -/
theorem matrixUnitsMulEquiv_map {T : Type*} [CommSemiring T] [Algebra R T] (g : S →ₐ[R] T)
    (x : (Matrix n n R ⊗[R] S)ˣ) :
    matrixUnitsMulEquiv R T n (Units.map
        (Algebra.TensorProduct.map (.id R (Matrix n n R)) g :
          Matrix n n R ⊗[R] S →* Matrix n n R ⊗[R] T) x) =
      Units.map (g.mapMatrix (m := n) : Matrix n n S →* Matrix n n T)
        (matrixUnitsMulEquiv R S n x) := by
  ext1
  simp only [coe_matrixUnitsMulEquiv, Units.coe_map, MonoidHom.coe_ofClass]
  induction (x : Matrix n n R ⊗[R] S) using TensorProduct.inductionOn with
  | tmul a s => ext i j; simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Units

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The two identifications of points with invertible matrices are natural. -/
private theorem matrixUnitsMulEquiv_mapValue {S T : CommAlgCat.{u} R} (g : S ⟶ T)
    (x : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R n) S)
    (y : HopfAlgebra.points (R := R)
      (H := coordinateHopfAlgebra R (Matrix (Fin n) (Fin n) R)) S)
    (h : GeneralLinear.pointsMulEquiv n x =
      matrixUnitsMulEquiv R S (Fin n) (pointsMulEquiv R _ S y)) :
    GeneralLinear.pointsMulEquiv n
        (AlgHom.mapValue (H := GeneralLinear.coordinateHopfAlgebra R n) g.hom x) =
      matrixUnitsMulEquiv R T (Fin n) (pointsMulEquiv R _ T
        (AlgHom.mapValue (H := coordinateHopfAlgebra R (Matrix (Fin n) (Fin n) R)) g.hom y)) := by
  rw [GeneralLinear.pointsMulEquiv_mapValue, h, pointsMulEquiv_mapValue, matrixUnitsMulEquiv_map]
  -- `Matrix.GeneralLinearGroup.map` is by definition the map on units of the entrywise map.
  rfl

/-- **The affine group of units of the matrix algebra `Mₙ(R)` is `GLₙ`.** The isomorphism matches
the points with the same invertible matrix. -/
def coordinateHopfAlgebraMatrixIso :
    coordinateHopfAlgebra R (Matrix (Fin n) (Fin n) R) ≅
      GeneralLinear.coordinateHopfAlgebra R n :=
  CommHopfAlgCat.isoOfPoints (fun S ↦ Matrix.GeneralLinearGroup (Fin n) S)
    (fun _ ↦ GeneralLinear.pointsMulEquiv n)
    (fun S ↦ (pointsMulEquiv R _ S).trans (matrixUnitsMulEquiv R S (Fin n)))
    fun g x y ↦ matrixUnitsMulEquiv_mapValue R n g x y

variable {R n} {S : Type u} [CommRing S] [Algebra R S]

/-- The point of the unit group of `Mₙ(R)` that corresponds to a point of `GLₙ` has the same
invertible matrix. -/
theorem matrixUnitsMulEquiv_comp_coordinateHopfAlgebraMatrixIso_hom
    (x : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] S)) :
    matrixUnitsMulEquiv R S (Fin n) (pointsMulEquiv R _ S
        (toConv (x.ofConv.comp (coordinateHopfAlgebraMatrixIso R n).hom.hom.toAlgHom))) =
      GeneralLinear.pointsMulEquiv n x := by
  unfold coordinateHopfAlgebraMatrixIso
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom_self
    (fun S ↦ Matrix.GeneralLinearGroup (Fin n) S) (fun _ ↦ GeneralLinear.pointsMulEquiv n)
    (fun S ↦ (pointsMulEquiv R _ S).trans (matrixUnitsMulEquiv R S (Fin n)))
    (fun g x y ↦ matrixUnitsMulEquiv_mapValue R n g x y) (.of R S) x

/-- The point of `GLₙ` that corresponds to a point of the unit group of `Mₙ(R)` has the same
invertible matrix. -/
theorem pointsMulEquiv_comp_coordinateHopfAlgebraMatrixIso_inv
    (y : WithConv (coordinateHopfAlgebra R (Matrix (Fin n) (Fin n) R) →ₐ[R] S)) :
    GeneralLinear.pointsMulEquiv n
        (toConv (y.ofConv.comp (coordinateHopfAlgebraMatrixIso R n).inv.hom.toAlgHom)) =
      matrixUnitsMulEquiv R S (Fin n) (pointsMulEquiv R _ S y) := by
  unfold coordinateHopfAlgebraMatrixIso
  exact CommHopfAlgCat.apply_comp_isoOfPoints_inv_self
    (fun S ↦ Matrix.GeneralLinearGroup (Fin n) S) (fun _ ↦ GeneralLinear.pointsMulEquiv n)
    (fun S ↦ (pointsMulEquiv R _ S).trans (matrixUnitsMulEquiv R S (Fin n)))
    (fun g x y ↦ matrixUnitsMulEquiv_mapValue R n g x y) (.of R S) y

end TauCeti.UnitGroup
