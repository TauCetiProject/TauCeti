/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Pi
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsIso
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Group

/-!
# The unit group of a split commutative algebra

The affine group of units of the algebra `R ^ n` is the split torus of rank `n`: both represent the
functor `A ↦ (Aˣ) ^ n` on commutative `R`-algebras.

## Main declarations

* `TauCeti.UnitGroup.splitPointsMulEquiv`: the points of the unit group of `R ^ n` over `A` are the
  families of `n` units of `A`.
* `TauCeti.UnitGroup.coordinateHopfAlgebraIsoSplitTorus`: the isomorphism with the split torus.
-/

public section

noncomputable section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.UnitGroup

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The points of the unit group of `R ^ n` over `A` are the families of `n` units of `A`. -/
def splitPointsMulEquiv (A : Type u) [CommRing A] [Algebra R A] :
    WithConv (coordinateHopfAlgebra R (Fin n → R) →ₐ[R] A) ≃* (Fin n → Aˣ) :=
  (pointsMulEquiv R (Fin n → R) A).trans <|
    (Units.mapEquiv ((Algebra.TensorProduct.comm R (Fin n → R) A).trans
      (Algebra.TensorProduct.piScalarRight R R A (Fin n))).toMulEquiv).trans MulEquiv.piUnits

variable {R n} {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The `i`-th coordinate of a point of the unit group of `R ^ n` is the image of the corresponding
unit of `R ^ n ⊗[R] A` under the `i`-th projection. -/
theorem coe_splitPointsMulEquiv_apply
    (x : WithConv (coordinateHopfAlgebra R (Fin n → R) →ₐ[R] A)) (i : Fin n) :
    (splitPointsMulEquiv R n A x i : A) =
      Algebra.TensorProduct.lid R A (Algebra.TensorProduct.map (Pi.evalAlgHom R (fun _ ↦ R) i)
        (.id R A) (pointsMulEquiv R (Fin n → R) A x : (Fin n → R) ⊗[R] A)) := by
  have h : (splitPointsMulEquiv R n A x i : A) = Algebra.TensorProduct.piScalarRight R R A (Fin n)
      (Algebra.TensorProduct.comm R (Fin n → R) A (pointsMulEquiv R (Fin n → R) A x)) i := by
    simp [splitPointsMulEquiv]
  rw [h]
  generalize (pointsMulEquiv R (Fin n → R) A x : (Fin n → R) ⊗[R] A) = t
  induction t with
  | tmul f a => simp
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]

/-- The coordinates of a point of the unit group of `R ^ n` are natural in the value algebra. -/
theorem splitPointsMulEquiv_mapValue (φ : A →ₐ[R] B)
    (x : WithConv (coordinateHopfAlgebra R (Fin n → R) →ₐ[R] A)) (i : Fin n) :
    splitPointsMulEquiv R n B (AlgHom.mapValue φ x) i =
      Units.map (φ : A →* B) (splitPointsMulEquiv R n A x i) := by
  apply Units.ext
  rw [coe_splitPointsMulEquiv_apply, pointsMulEquiv_mapValue, Units.coe_map, Units.coe_map]
  refine Eq.trans ?_ (congrArg φ (coe_splitPointsMulEquiv_apply x i)).symm
  generalize (pointsMulEquiv R (Fin n → R) A x : (Fin n → R) ⊗[R] A) = t
  induction t with
  | tmul f a => simp
  | add s t hs ht =>
    rw [MonoidHom.coe_ofClass] at hs ht ⊢
    simp only [map_add, hs, ht]

variable (R n)

/-- The points of the split torus of rank `n`, on objects of the category of algebras. -/
private def torusPointsEquiv (A : CommAlgCat.{u} R) :
    HopfAlgebra.points (R := R) (H := (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (Fin n))).obj) A ≃* (Fin n → Aˣ) :=
  SplitTorus.pointsMulEquiv

/-- The points of the unit group of `R ^ n`, on objects of the category of algebras. -/
private def unitGroupPointsEquiv (A : CommAlgCat.{u} R) :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (Fin n → R)) A ≃* (Fin n → Aˣ) :=
  splitPointsMulEquiv R n A

private theorem points_naturality {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (x : HopfAlgebra.points (R := R) (H := (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (Fin n))).obj) A)
    (y : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (Fin n → R)) A)
    (h : torusPointsEquiv R n A x = unitGroupPointsEquiv R n A y) :
    torusPointsEquiv R n B (AlgHom.mapValue (H := (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (Fin n))).obj) f.hom x) = unitGroupPointsEquiv R n B
        (AlgHom.mapValue (H := coordinateHopfAlgebra R (Fin n → R)) f.hom y) :=
  funext fun i ↦ (SplitTorus.pointsMulEquiv_mapValue f.hom x i).trans <|
    (congrArg (Units.map (f.hom : A →* B)) (congrFun h i)).trans
      (splitPointsMulEquiv_mapValue f.hom y i).symm

/-- **The unit group of `R ^ n` is the split torus of rank `n`.** The isomorphism matches the points
with the same coordinates. -/
def coordinateHopfAlgebraIsoSplitTorus :
    coordinateHopfAlgebra R (Fin n → R) ≅
      (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (Fin n))).obj :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ Fin n → Aˣ) (torusPointsEquiv R n)
    (unitGroupPointsEquiv R n) (points_naturality R n)

variable {R n}

/-- Precomposition with `coordinateHopfAlgebraIsoSplitTorus` preserves the coordinates of points. -/
theorem splitPointsMulEquiv_comp_coordinateHopfAlgebraIsoSplitTorus_hom
    (x : WithConv (MonoidAlgebra R (Multiplicative (Fin n →₀ ℤ)) →ₐ[R] A)) :
    splitPointsMulEquiv R n A (toConv (x.ofConv.comp
      ((coordinateHopfAlgebraIsoSplitTorus R n).hom.hom : coordinateHopfAlgebra R (Fin n → R) →ₐ[R]
        MonoidAlgebra R (Multiplicative (Fin n →₀ ℤ))))) = SplitTorus.pointsMulEquiv x := by
  unfold coordinateHopfAlgebraIsoSplitTorus
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom_self (fun A ↦ Fin n → Aˣ) (torusPointsEquiv R n)
    (unitGroupPointsEquiv R n) (points_naturality R n) (.of R A) x

/-- Precomposition with the inverse of `coordinateHopfAlgebraIsoSplitTorus` preserves the
coordinates of points. -/
theorem pointsMulEquiv_comp_coordinateHopfAlgebraIsoSplitTorus_inv
    (y : WithConv (coordinateHopfAlgebra R (Fin n → R) →ₐ[R] A)) :
    SplitTorus.pointsMulEquiv (toConv (y.ofConv.comp
      ((coordinateHopfAlgebraIsoSplitTorus R n).inv.hom :
        MonoidAlgebra R (Multiplicative (Fin n →₀ ℤ)) →ₐ[R]
          coordinateHopfAlgebra R (Fin n → R)))) = splitPointsMulEquiv R n A y := by
  unfold coordinateHopfAlgebraIsoSplitTorus
  exact CommHopfAlgCat.apply_comp_isoOfPoints_inv_self (fun A ↦ Fin n → Aˣ) (torusPointsEquiv R n)
    (unitGroupPointsEquiv R n) (points_naturality R n) (.of R A) y

end TauCeti.UnitGroup
