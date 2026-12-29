/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import Mathlib.AlgebraicGeometry.Limits

/-!
# Scheme-valued points of a Chevalley group scheme

Let `G` be the group scheme over `ℤ` of a Chevalley datum `D` and `O` its coordinate algebra. The
identity of `O` corresponds to the *universal point* `ChevalleyDatum.universalPoint` in `G(O)`,
whose matrix is the universal matrix. Every point `g` of `G` over a commutative ring `A` is its
image under a unique ring homomorphism `O → A`, evaluation at `g` (`ChevalleyDatum.evalRingHom`).

Geometrically, `ChevalleyDatum.schemePointsMulEquiv` identifies the group of morphisms `Spec A ⟶ G`
over `ℤ` with the group of matrices `D.points A`. Under this identification the left translation of
the scheme `G` by the section attached to an integral point `n` multiplies points by `n`.

## Main definitions

* `ChevalleyDatum.universalPoint`: the universal point of the group scheme.
* `ChevalleyDatum.evalRingHom`: evaluation of regular functions at a point.
* `ChevalleyDatum.groupSchemePointMulEquiv`, `ChevalleyDatum.schemePointsMulEquiv`: morphisms from
  `Spec A` to the group scheme as homomorphisms out of the coordinate algebra, and as matrices.
* `ChevalleyDatum.integralSection`: the section over `ℤ` given by an integral point.

## Main results

* `ChevalleyDatum.existsUnique_map_universalPoint_eq`: every point is the image of the universal
  point under a unique homomorphism.
* `ChevalleyDatum.schemePointsMulEquiv_specMap_comp`: the identification of scheme-valued points
  with matrices commutes with change of the value ring.
* `ChevalleyDatum.schemePointsMulEquiv_comp_leftTranslation`: translation by an integral point is
  multiplication on points.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.UniversalEnvelopingAlgebra WithConv
open scoped CategoryTheory.MonObj

namespace TauCeti.DynkinType.ChevalleyDatum

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The universal point of the group scheme of a Chevalley datum, with values in its coordinate
algebra: the point corresponding to the identity homomorphism. -/
def universalPoint : D.points D.coordinateHopfAlgebra :=
  (D.pointsPresentation _).mulEquiv (A := CommAlgCat.of ℤ D.coordinateHopfAlgebra)
    (toConv (AlgHom.id ℤ _))

/-- The matrix of the universal point is the universal matrix. -/
@[simp]
theorem coe_universalPoint :
    ((D.universalPoint : Matrix.GeneralLinearGroup (Fin D.dim) D.coordinateHopfAlgebra) :
      Matrix (Fin D.dim) (Fin D.dim) D.coordinateHopfAlgebra) = D.coordinateMatrix := by
  rw [universalPoint, ← D.map_coordinateMatrix, AlgHom.coe_id, Matrix.map_id]

/-- Specializing the universal point along `f` gives the point corresponding to `f`. -/
theorem map_universalPoint {A : Type*} [CommRing A] [Algebra ℤ A]
    (f : D.coordinateHopfAlgebra →ₐ[ℤ] A) :
    (D.pointsPresentation _).map (D.pointsPresentation A) f.toRingHom D.universalPoint =
      (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) (toConv f) := by
  refine Subtype.ext <| Units.ext ?_
  rw [← D.map_coordinateMatrix, GeneralLinear.IntegralPointsPresentation.coe_map,
    Matrix.GeneralLinearGroup.val_map_apply, coe_universalPoint]
  rfl

/-- The ring homomorphism out of the coordinate algebra corresponding to a point: evaluation of
regular functions at the point. -/
def evalRingHom {A : Type*} [CommRing A] (g : D.points A) : D.coordinateHopfAlgebra →+* A :=
  (((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).symm g).ofConv.toRingHom

/-- Every point is the specialization of the universal point along evaluation at the point. -/
@[simp]
theorem map_evalRingHom_universalPoint {A : Type*} [CommRing A] (g : D.points A) :
    (D.pointsPresentation _).map (D.pointsPresentation A) (D.evalRingHom g) D.universalPoint = g :=
  (D.map_universalPoint _).trans <| by rw [toConv_ofConv, MulEquiv.apply_symm_apply]

/-- Homomorphisms out of the coordinate algebra agree if they agree on the universal point. -/
theorem coordinateHopfAlgebra_ringHom_ext {A : Type*} [CommRing A]
    {f g : D.coordinateHopfAlgebra →+* A}
    (h : (D.pointsPresentation _).map (D.pointsPresentation A) f D.universalPoint =
      (D.pointsPresentation _).map (D.pointsPresentation A) g D.universalPoint) : f = g := by
  let f' : D.coordinateHopfAlgebra →ₐ[ℤ] A := { f with commutes' := fun r => by simp }
  let g' : D.coordinateHopfAlgebra →ₐ[ℤ] A := { g with commutes' := fun r => by simp }
  have h' : f' = g' := by
    refine D.coordinateHopfAlgebra_algHom_ext (Matrix.ext fun i j => ?_)
    have hij := congrArg (fun x : D.points A =>
      ((x : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) i j) h
    dsimp only at hij
    rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply,
      GeneralLinear.IntegralPointsPresentation.coe_map_apply, coe_universalPoint] at hij
    exact hij
  exact congrArg AlgHom.toRingHom h'

/-- Evaluating the universal matrix at a point gives the matrix of the point. -/
@[simp]
theorem map_evalRingHom_coordinateMatrix {A : Type*} [CommRing A] (g : D.points A) :
    D.coordinateMatrix.map (D.evalRingHom g) =
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) := by
  conv_rhs => rw [← D.map_evalRingHom_universalPoint g]
  rw [GeneralLinear.IntegralPointsPresentation.coe_map, Matrix.GeneralLinearGroup.val_map_apply,
    coe_universalPoint]

/-- Evaluation at a point is the homomorphism corresponding to it under the representing
equivalence, for any `ℤ`-algebra structure on the value ring. -/
theorem evalRingHom_eq_mulEquiv_symm {A : Type*} [CommRing A] [Algebra ℤ A] (g : D.points A) :
    D.evalRingHom g =
      (((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).symm g).ofConv.toRingHom := by
  apply D.coordinateHopfAlgebra_ringHom_ext
  rw [map_evalRingHom_universalPoint, map_universalPoint, toConv_ofConv, MulEquiv.apply_symm_apply]

/-- **Every point is a unique specialization of the universal point.** -/
theorem existsUnique_map_universalPoint_eq {A : Type*} [CommRing A] (g : D.points A) :
    ∃! f : D.coordinateHopfAlgebra →+* A,
      (D.pointsPresentation _).map (D.pointsPresentation A) f D.universalPoint = g :=
  ⟨_, D.map_evalRingHom_universalPoint g, fun _ hf =>
    D.coordinateHopfAlgebra_ringHom_ext (hf.trans (D.map_evalRingHom_universalPoint g).symm)⟩

/-- Evaluation at a specialized point is evaluation at the point followed by the specialization. -/
theorem evalRingHom_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g : D.points A) :
    D.evalRingHom ((D.pointsPresentation A).map (D.pointsPresentation B) f g) =
      f.comp (D.evalRingHom g) := by
  apply D.coordinateHopfAlgebra_ringHom_ext
  rw [map_evalRingHom_universalPoint,
    GeneralLinear.IntegralPointsPresentation.map_comp _ (D.pointsPresentation A),
    MonoidHom.comp_apply, map_evalRingHom_universalPoint]

/-- The points of the coordinate algebra with values in `A` are the morphisms from `Spec A` to the
group scheme over `ℤ`, as groups. -/
def groupSchemePointMulEquiv (A : Type) [CommRing A] :
    WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A) ≃*
      ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :=
  CommHopfAlgCat.mapMulEquivOfPresentation D.coordinateHopfAlgebra A
    (kostantToralGroupScheme_eq_hopfSpec _ _ _ _ _ _ _ _)

/-- The morphism of schemes underlying a point is the spectrum of its homomorphism. -/
theorem groupSchemePointMulEquiv_apply_left (A : Type) [CommRing A]
    (q : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    (D.groupSchemePointMulEquiv A q).left =
      Spec.map (CommRingCat.ofHom q.ofConv.toRingHom) ≫ eqToHom D.groupScheme_X_left.symm :=
  CommHopfAlgCat.mapMulEquivOfPresentation_apply_left D.coordinateHopfAlgebra A
    (kostantToralGroupScheme_eq_hopfSpec _ _ _ _ _ _ _ _) D.groupScheme_X_left _

/-- Changing the value ring of a point is precomposition with the map of spectra. -/
theorem specMap_comp_groupSchemePointMulEquiv {A B : Type} [CommRing A] [CommRing B]
    (f : A →ₐ[ℤ] B) (q : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of ℤ)) ≫
        D.groupSchemePointMulEquiv A q =
      D.groupSchemePointMulEquiv B (toConv (f.comp q.ofConv)) := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, groupSchemePointMulEquiv_apply_left, groupSchemePointMulEquiv_apply_left]
  have h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom q.ofConv.toRingHom) =
        Spec.map (CommRingCat.ofHom (f.comp q.ofConv).toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ eqToHom D.groupScheme_X_left.symm) h)

/-- **Scheme-valued points are matrix points**: the group of morphisms from `Spec A` to the group
scheme over `ℤ` is the group `D.points A` of matrices. -/
def schemePointsMulEquiv (A : Type) [CommRing A] :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) ≃*
      D.points A :=
  (D.groupSchemePointMulEquiv A).symm.trans
    (show WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A) ≃* D.points A from
      (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A))

/-- The matrix point of the morphism attached to a homomorphism out of the coordinate algebra is the
specialization of the universal point along the homomorphism. -/
theorem schemePointsMulEquiv_groupSchemePointMulEquiv (A : Type) [CommRing A]
    (q : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
    D.schemePointsMulEquiv A (D.groupSchemePointMulEquiv A q) =
      (D.pointsPresentation _).map (D.pointsPresentation A) q.ofConv.toRingHom
        D.universalPoint := by
  rw [schemePointsMulEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact (D.map_universalPoint q.ofConv).symm

/-- The morphism of schemes underlying a matrix point is the spectrum of evaluation at the
point. -/
theorem schemePointsMulEquiv_symm_apply_left (A : Type) [CommRing A] (g : D.points A) :
    ((D.schemePointsMulEquiv A).symm g).left =
      Spec.map (CommRingCat.ofHom (D.evalRingHom g)) ≫ eqToHom D.groupScheme_X_left.symm :=
  D.groupSchemePointMulEquiv_apply_left A _

/-- The comparison commutes with change of the value ring. -/
theorem schemePointsMulEquiv_specMap_comp {A B : Type} [CommRing A] [CommRing B] (f : A →ₐ[ℤ] B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    D.schemePointsMulEquiv B
        ((Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of ℤ)) ≫ p) =
      (D.pointsPresentation A).map (D.pointsPresentation B) f.toRingHom
        (D.schemePointsMulEquiv A p) := by
  obtain ⟨q, rfl⟩ := (D.groupSchemePointMulEquiv A).surjective p
  rw [specMap_comp_groupSchemePointMulEquiv, schemePointsMulEquiv_groupSchemePointMulEquiv,
    schemePointsMulEquiv_groupSchemePointMulEquiv]
  exact DFunLike.congr_fun ((D.pointsPresentation _).map_comp (D.pointsPresentation A)
    (D.pointsPresentation B) q.ofConv.toRingHom f.toRingHom) D.universalPoint

/-- The section `Spec ℤ ⟶ G` of the group scheme given by an integral point: the spectrum of
evaluation at the point. -/
def integralSection (n : D.points ℤ) :
    𝟙_ (Over (Spec (CommRingCat.of ℤ))) ⟶ D.groupScheme.X :=
  Over.homMk (Spec.map (CommRingCat.ofHom (D.evalRingHom n)) ≫
    eqToHom D.groupScheme_X_left.symm) (specZIsTerminal.hom_ext _ _)

/-- The underlying morphism of the section given by an integral point is the spectrum of evaluation
at the point. -/
@[simp]
theorem integralSection_left (n : D.points ℤ) :
    (D.integralSection n).left =
      Spec.map (CommRingCat.ofHom (D.evalRingHom n)) ≫ eqToHom D.groupScheme_X_left.symm :=
  (rfl)

/-- The section given by an integral point `n`, restricted to `Spec A`, is the image of `n` in the
`A`-valued points. -/
theorem toUnit_comp_integralSection (A : Type) [CommRing A] (n : D.points ℤ) :
    toUnit ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ))) ≫ D.integralSection n =
      (D.schemePointsMulEquiv A).symm
        ((D.pointsPresentation ℤ).map (D.pointsPresentation A) (Int.castRingHom A) n) := by
  apply Over.OverMorphism.ext
  rw [schemePointsMulEquiv_symm_apply_left, evalRingHom_map, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc, RingHom.ext_int (Int.castRingHom A) (algebraMap ℤ A)]
  rfl

/-- The structure morphism of `Spec ℤ` over itself is an epimorphism in schemes over `ℤ`: it is the
identity of `Spec ℤ`. -/
private theorem epi_toUnit_specInt :
    Epi (toUnit ((Spec (CommRingCat.of ℤ)).asOver (Spec (CommRingCat.of ℤ)))) := by
  -- The forgetful functor to schemes takes a morphism to its underlying morphism `left`.
  have h : IsIso ((Over.forget _).map
      (toUnit ((Spec (CommRingCat.of ℤ)).asOver (Spec (CommRingCat.of ℤ))))) := by
    have h' : (Over.forget _).map
        (toUnit ((Spec (CommRingCat.of ℤ)).asOver (Spec (CommRingCat.of ℤ)))) =
          𝟙 (Spec (CommRingCat.of ℤ)) := specZIsTerminal.hom_ext _ _
    rw [h']
    exact IsIso.id _
  have := isIso_of_reflects_iso
    (toUnit ((Spec (CommRingCat.of ℤ)).asOver (Spec (CommRingCat.of ℤ)))) (Over.forget _)
  infer_instance

/-- The section given by a product of integral points is the product of the sections. -/
@[simp]
theorem integralSection_mul (m n : D.points ℤ) :
    D.integralSection (m * n) = D.integralSection m * D.integralSection n := by
  have := epi_toUnit_specInt
  rw [← cancel_epi (toUnit ((Spec (CommRingCat.of ℤ)).asOver (Spec (CommRingCat.of ℤ)))),
    MonObj.comp_mul, toUnit_comp_integralSection, toUnit_comp_integralSection,
    toUnit_comp_integralSection, map_mul, map_mul]

/-- The section given by the identity is the identity section. -/
@[simp]
theorem integralSection_one : D.integralSection 1 = 1 := by
  simpa using D.integralSection_mul 1 1

/-- **Left translation of the group scheme by an integral point `n` is multiplication by `n` on
points** with values in every commutative ring. -/
theorem schemePointsMulEquiv_comp_leftTranslation (A : Type) [CommRing A] (n : D.points ℤ)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    D.schemePointsMulEquiv A (p ≫ (leftTranslation (D.integralSection n)).hom) =
      (D.pointsPresentation ℤ).map (D.pointsPresentation A) (Int.castRingHom A) n *
        D.schemePointsMulEquiv A p := by
  rw [comp_leftTranslation_hom, map_mul, toUnit_comp_integralSection, MulEquiv.apply_symm_apply]

end

end TauCeti.DynkinType.ChevalleyDatum
