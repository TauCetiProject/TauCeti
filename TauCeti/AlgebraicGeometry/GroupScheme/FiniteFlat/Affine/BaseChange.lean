/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback
import all TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
import all TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.BaseChange

/-!
# Pulling back finite locally free commutative group schemes to affine charts

For a triangle of schemes over a base with two affine vertices, `toAffineBaseChangeIso`
identifies affine base change of the first restriction with restriction to the second
vertex. Its underlying group isomorphism is the comparison of iterated pullbacks.
The comparisons respect towers of affine charts by `toAffineBaseChangeIso_hom_comp`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable {X : Scheme.{u}} (G : FiniteFlatCommGroupScheme X)
  {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {f : Spec (CommRingCat.of R) ⟶ X} {g : Spec (CommRingCat.of S) ⟶ X}

/-- Restricting to an affine chart and then extending scalars agrees with restriction
along the composite map to the base. -/
public noncomputable def toAffineBaseChangeIso (h : Spec.algebraMap R S ≫ f = g) :
    (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj
      ((toAffine (CommRingCat.of R)).obj (G.baseChange f)) ≅
    (toAffine (CommRingCat.of S)).obj (G.baseChange g) :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    ((Over.mapGrpPullbackCompOfEq _ h).app (Grp.mk G.toOver)))

/-- The scalar extension of a chart has the iterated pullback as its group object. -/
public theorem baseChangeFunctor_obj_toAffine_obj_baseChange_obj_obj
    (S : Type u) [CommRing S] [Algebra R S]
    (f : Spec (CommRingCat.of R) ⟶ X) :
    ((FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor R S).obj
      ((toAffine _).obj (G.baseChange f))).obj.obj =
      (Over.pullback (Spec.algebraMap R S)).mapGrp.obj
        ((Over.pullback f).mapGrp.obj (Grp.mk G.toOver)) := by
  rw [FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor_obj_obj_obj,
    toAffine_obj_obj_obj, grpMk_baseChange]

/-- On group objects the forward map is the pullback comparison. -/
@[simp] public theorem toAffineBaseChangeIso_hom_hom_hom (h : Spec.algebraMap R S ≫ f = g) :
    (G.toAffineBaseChangeIso h).hom.hom.hom =
      eqToHom (G.baseChangeFunctor_obj_toAffine_obj_baseChange_obj_obj S f) ≫
      (Over.mapGrpPullbackCompOfEq _ h).hom.app (Grp.mk G.toOver) ≫
      eqToHom (G.grpMk_baseChange g).symm := by
  rw [toAffineBaseChangeIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  -- The inner isoMk_hom cannot match the chart objects against the chosen pullbacks.
  simp only [ObjectProperty.isoMk, ObjectProperty.homMk, Iso.app_hom]
  exact eq_conj_eqToHom _ -- Both chart identifications are reflexive.

open FiniteLocallyFreeCommAffineGroupSchemeCat
  (baseChangeFunctorTowerIso baseChangeFunctorTowerIso_hom_app_hom_hom)
open FiniteLocallyFreeCommAffineGroupSchemeCat renaming baseChangeFunctor → pull

/-- The inverse chart comparison gives the inverse comparison on group objects. -/
@[simp] public theorem toAffineBaseChangeIso_inv_hom_hom (h : Spec.algebraMap R S ≫ f = g) :
    (G.toAffineBaseChangeIso h).inv.hom.hom =
      eqToHom (G.grpMk_baseChange g) ≫
      (Over.mapGrpPullbackCompOfEq _ h).inv.app (Grp.mk G.toOver) ≫
      eqToHom (G.baseChangeFunctor_obj_toAffine_obj_baseChange_obj_obj S f).symm := by
  rw [toAffineBaseChangeIso, ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]
  -- The inner isoMk_inv cannot match the chart objects against the chosen pullbacks.
  simp only [ObjectProperty.isoMk, ObjectProperty.homMk, Iso.app_inv]
  exact eq_conj_eqToHom _ -- Both chart identifications are reflexive.

-- The chosen group objects make both transports in each projection reflexive.
private theorem pull_map_grp
    {A B : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (a : A ⟶ B) :
    ((pull R S).map a).hom.hom = (Over.pullback (Spec.algebraMap R S)).mapGrp.map a.hom.hom :=
  (FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor_map_hom_hom R S a).trans
    (eq_conj_eqToHom _).symm

private theorem toAffineBaseChangeIso_hom_grp (h : Spec.algebraMap R S ≫ f = g) :
    (G.toAffineBaseChangeIso h).hom.hom.hom =
      (Over.mapGrpPullbackCompOfEq _ h).hom.app (Grp.mk G.toOver) :=
  (G.toAffineBaseChangeIso_hom_hom_hom h).trans (eq_conj_eqToHom _).symm

/-- The chart comparison commutes with restriction of a homomorphism. -/
@[reassoc]
public theorem toAffineBaseChangeIso_hom_naturality {G H : FiniteFlatCommGroupScheme X}
    (h : Spec.algebraMap R S ≫ f = g) (a : G ⟶ H) :
    (pull R S).map ((toAffine _).map ((baseChangeFunctor f).map a)) ≫
        (H.toAffineBaseChangeIso h).hom =
      (G.toAffineBaseChangeIso h).hom ≫ (toAffine _).map ((baseChangeFunctor g).map a) := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pull_map_grp,
    toAffine_map_hom_hom, map_grp, toAffineBaseChangeIso_hom_grp]
  exact (Over.mapGrpPullbackCompOfEq _ h).hom.naturality a.hom

/-- Scalar extension of an affine restriction agrees naturally with direct restriction. -/
public noncomputable def toAffineBaseChangeNatIso (h : Spec.algebraMap R S ≫ f = g) :
    baseChangeFunctor f ⋙ toAffine (CommRingCat.of R) ⋙ pull R S ≅
      baseChangeFunctor g ⋙ toAffine (CommRingCat.of S) :=
  NatIso.ofComponents (fun G ↦ G.toAffineBaseChangeIso h)
    (fun a ↦ toAffineBaseChangeIso_hom_naturality h a)

/-- The forward component is the chart comparison. -/
@[simp] public theorem toAffineBaseChangeNatIso_hom_app (h : Spec.algebraMap R S ≫ f = g) :
    (toAffineBaseChangeNatIso h).hom.app G = (G.toAffineBaseChangeIso h).hom := (rfl)

/-- The inverse component is the inverse chart comparison. -/
@[simp] public theorem toAffineBaseChangeNatIso_inv_app (h : Spec.algebraMap R S ≫ f = g) :
    (toAffineBaseChangeNatIso h).inv.app G = (G.toAffineBaseChangeIso h).inv := (rfl)

variable {T : Type u} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  {i : Spec (CommRingCat.of T) ⟶ X}

/-- The comparisons for two successive affine restrictions agree with direct restriction
under the tower comparison. -/
@[reassoc]
public theorem toAffineBaseChangeIso_hom_comp (h : Spec.algebraMap R S ≫ f = g)
    (l : Spec.algebraMap R T ≫ f = i) :
    (pull S T).map (G.toAffineBaseChangeIso h).hom ≫
        (G.toAffineBaseChangeIso
          (Category.comp_eq_of_comp_eq (Spec.algebraMap_comp_algebraMap R S T) h l)).hom =
      (baseChangeFunctorTowerIso R S T).hom.app ((toAffine (CommRingCat.of R)).obj
        (G.baseChange f)) ≫
        (G.toAffineBaseChangeIso l).hom := by
  refine ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ?_)
  -- The chart and tower comparisons use the same chosen pullbacks at both endpoints.
  simp only [ObjectProperty.FullSubcategory.comp_hom, pull_map_grp, toAffineBaseChangeIso_hom_grp,
    (baseChangeFunctorTowerIso_hom_app_hom_hom R S T
      ((toAffine _).obj (G.baseChange f))).trans (eq_conj_eqToHom _).symm]
  exact Over.mapGrpPullbackCompOfEq_hom_app_comp
    (Spec.algebraMap_comp_algebraMap R S T) h l (Grp.mk G.toOver)

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
