/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Group

/-!
# The unit group of a split commutative algebra

Let `ι` be a finite type. The affine group of units of the algebra `ι → R` is the split torus on
`ι`: both represent the functor `A ↦ (ι → Aˣ)` on commutative `R`-algebras. For `ι = Fin n` this is
the split torus of rank `n`.

## Main declarations

* `TauCeti.UnitGroup.splitPointsMulEquiv`: the points of the unit group of `ι → R` over `A` are the
  families of units of `A` indexed by `ι`.
* `TauCeti.UnitGroup.coordinateHopfAlgebraIsoSplitTorus`: the isomorphism with the split torus.
-/

public section

noncomputable section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.UnitGroup

universe u

variable (R : Type u) [CommRing R] (ι : Type) [Finite ι]

/-- The points of the unit group of `ι → R` over `A` are the families of units of `A` indexed by
`ι`. -/
def splitPointsMulEquiv (A : Type u) [CommRing A] [Algebra R A] :
    WithConv (coordinateHopfAlgebra R (ι → R) →ₐ[R] A) ≃* (ι → Aˣ) :=
  (pointsMulEquiv R (ι → R) A).trans <| (piMulEquiv R (fun _ : ι ↦ R) A).trans <|
    .piCongrRight fun _ ↦ Units.mapEquiv (Algebra.TensorProduct.lid R A).toMulEquiv

variable {R ι} {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The `i`-th coordinate of a point of the unit group of `ι → R` is the image of the corresponding
unit of `(ι → R) ⊗[R] A` under the `i`-th projection. -/
theorem coe_splitPointsMulEquiv_apply
    (x : WithConv (coordinateHopfAlgebra R (ι → R) →ₐ[R] A)) (i : ι) :
    (splitPointsMulEquiv R ι A x i : A) =
      Algebra.TensorProduct.lid R A (Algebra.TensorProduct.map (Pi.evalAlgHom R (fun _ ↦ R) i)
        (.id R A) (pointsMulEquiv R (ι → R) A x : (ι → R) ⊗[R] A)) := by
  simp [splitPointsMulEquiv]

/-- The coordinates of a point of the unit group of `ι → R` are natural in the value algebra. -/
theorem splitPointsMulEquiv_mapValue (φ : A →ₐ[R] B)
    (x : WithConv (coordinateHopfAlgebra R (ι → R) →ₐ[R] A)) (i : ι) :
    splitPointsMulEquiv R ι B (AlgHom.mapValue φ x) i =
      Units.map (φ : A →* B) (splitPointsMulEquiv R ι A x i) := by
  apply Units.ext
  simp only [splitPointsMulEquiv, MulEquiv.trans_apply, pointsMulEquiv_mapValue,
    MulEquiv.piCongrRight_apply, piMulEquiv_map, Units.coe_mapEquiv, Units.coe_map]
  exact DFunLike.congr_fun (Algebra.TensorProduct.lid_comp_map_id φ)
    (piMulEquiv R (fun _ : ι ↦ R) A (pointsMulEquiv R (ι → R) A x) i : R ⊗[R] A)

variable (R ι)

/-- The points of the split torus on `ι`, on objects of the category of algebras. -/
private def torusPointsEquiv (A : CommAlgCat.{u} R) :
    HopfAlgebra.points (R := R) (H := (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup ι)).obj) A ≃* (ι → Aˣ) :=
  SplitTorus.pointsMulEquiv

/-- The points of the unit group of `ι → R`, on objects of the category of algebras. -/
private def unitGroupPointsEquiv (A : CommAlgCat.{u} R) :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (ι → R)) A ≃* (ι → Aˣ) :=
  splitPointsMulEquiv R ι A

private theorem points_naturality {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (x : HopfAlgebra.points (R := R) (H := (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup ι)).obj) A)
    (y : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (ι → R)) A)
    (h : torusPointsEquiv R ι A x = unitGroupPointsEquiv R ι A y) :
    torusPointsEquiv R ι B (AlgHom.mapValue (H := (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup ι)).obj) f.hom x) = unitGroupPointsEquiv R ι B
        (AlgHom.mapValue (H := coordinateHopfAlgebra R (ι → R)) f.hom y) :=
  funext fun i ↦ (SplitTorus.pointsMulEquiv_mapValue f.hom x i).trans <|
    (congrArg (Units.map (f.hom : A →* B)) (congrFun h i)).trans
      (splitPointsMulEquiv_mapValue f.hom y i).symm

/-- **The unit group of `ι → R` is the split torus on `ι`.** The isomorphism matches the points with
the same coordinates. -/
def coordinateHopfAlgebraIsoSplitTorus :
    coordinateHopfAlgebra R (ι → R) ≅
      (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup ι)).obj :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ ι → Aˣ) (torusPointsEquiv R ι)
    (unitGroupPointsEquiv R ι) (points_naturality R ι)

variable {R ι}

/-- Precomposition with `coordinateHopfAlgebraIsoSplitTorus` preserves the coordinates of points. -/
theorem splitPointsMulEquiv_comp_coordinateHopfAlgebraIsoSplitTorus_hom
    (x : WithConv (MonoidAlgebra R (Multiplicative (ι →₀ ℤ)) →ₐ[R] A)) :
    splitPointsMulEquiv R ι A (toConv (x.ofConv.comp
      ((coordinateHopfAlgebraIsoSplitTorus R ι).hom.hom : coordinateHopfAlgebra R (ι → R) →ₐ[R]
        MonoidAlgebra R (Multiplicative (ι →₀ ℤ))))) = SplitTorus.pointsMulEquiv x := by
  unfold coordinateHopfAlgebraIsoSplitTorus
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom_self (fun A ↦ ι → Aˣ) (torusPointsEquiv R ι)
    (unitGroupPointsEquiv R ι) (points_naturality R ι) (.of R A) x

/-- Precomposition with the inverse of `coordinateHopfAlgebraIsoSplitTorus` preserves the
coordinates of points. -/
theorem pointsMulEquiv_comp_coordinateHopfAlgebraIsoSplitTorus_inv
    (y : WithConv (coordinateHopfAlgebra R (ι → R) →ₐ[R] A)) :
    SplitTorus.pointsMulEquiv (toConv (y.ofConv.comp
      ((coordinateHopfAlgebraIsoSplitTorus R ι).inv.hom :
        MonoidAlgebra R (Multiplicative (ι →₀ ℤ)) →ₐ[R]
          coordinateHopfAlgebra R (ι → R)))) = splitPointsMulEquiv R ι A y := by
  unfold coordinateHopfAlgebraIsoSplitTorus
  exact CommHopfAlgCat.apply_comp_isoOfPoints_inv_self (fun A ↦ ι → Aˣ) (torusPointsEquiv R ι)
    (unitGroupPointsEquiv R ι) (points_naturality R ι) (.of R A) y

end TauCeti.UnitGroup
