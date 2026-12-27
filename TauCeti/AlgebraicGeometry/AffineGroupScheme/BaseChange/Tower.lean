/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.FunctorTower
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback
import all TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence

/-!
# Hopf spectra over a tower of commutative rings

For a commutative Hopf algebra, `hopfSpecBaseChangeNatIso_inv_comp` identifies the
two successive inverse base change comparisons with the direct comparison via
`baseChangeFunctorTowerIso` and the tensor product tower isomorphism.
On coordinates the inverse tensor product comparison inserts the unit of the intermediate ring.
-/

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace TauCeti.AffineGroupSchemeCat

open TauCeti renaming commHopfAlgCatOpEquivAffineGroupSchemeCat → E

variable {R : Type u} (S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]

variable [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- For any commutative Hopf algebra, the two successive inverse base change comparisons
agree with direct base change via the tensor product tower isomorphism. -/
@[reassoc]
public theorem hopfSpecBaseChangeNatIso_inv_comp (H : CommHopfAlgCat.{u} R) :
    (hopfSpecBaseChangeNatIso (S := T)).inv.app (op (CommHopfAlgCat.baseChange (K := S) H)) ≫
      (baseChangeFunctor (CommRingCat.ofHom (algebraMap S T))).map
        ((hopfSpecBaseChangeNatIso (S := S)).inv.app (op H)) ≫
      (baseChangeFunctorTowerIso R S T).hom.app ((E (CommRingCat.of R)).functor.obj (op H)) =
      (E (CommRingCat.of T)).functor.map
        (CommHopfAlgCat.baseChangeTowerIso (E := S) R T H).inv.op ≫
        (hopfSpecBaseChangeNatIso (S := T)).inv.app (op H) := by
  have h : ∀ G : AffineGroupSchemeCat (CommRingCat.of R),
      (baseChangeFunctorTowerIso R S T).hom.app G =
        ObjectProperty.homMk (Y := (baseChangeFunctor (CommRingCat.ofHom (algebraMap R T))).obj G)
          ((Over.mapGrpPullbackCompOfEq _ (Spec.algebraMap_comp_algebraMap R S T)).hom.app G.obj) :=
    fun G ↦ ObjectProperty.hom_ext _ (baseChangeFunctorTowerIso_hom_app_hom R S T G)
  rw [h]
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  refine Over.pullback_mapGrp_hom_ext (f := Spec.algebraMap R T)
    (G := ((E (CommRingCat.of R)).functor.obj (op H)).obj) ?_
  simp only [Grp.comp_hom_hom]
  rw [baseChangeFunctor_map, hom_baseChangeMap, Functor.mapGrp_map_hom_hom]
  dsimp only [ObjectProperty.homMk]
  simp only [hopfSpecBaseChangeNatIso_inv_app, unop_op]
  -- The objects of baseChangeFunctor are the chosen Over.pullback group objects.
  -- Their implicit affine endpoints hide the slice objects from rw.
  refine (Over.mapGrpPullbackCompOfEq_hom_app_left_fst
    (Spec.algebraMap_comp_algebraMap R S T) ((E (CommRingCat.of R)).functor.obj (op H)).obj
    (hopfSpecBaseChangeIso (S := S) H).inv.hom.hom.hom
    (hopfSpecBaseChangeIso (S := T)
      (CommHopfAlgCat.baseChange (K := S) H)).inv.hom.hom.hom).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  -- The transports in the projection formula are identities on the spectra.
  have proj {A : Type u} (B : Type u) [CommRing A] [CommRing B] [Algebra A B]
      (K : CommHopfAlgCat.{u} A) :=
    (K.hopfSpecBaseChangeIso_inv_fst (S := B)).trans
      (eq_conj_eqToHom (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := K)).toRingHom))).symm
  refine (congrArg₂ (fun a b ↦ a ≫ b)
    (proj T (CommHopfAlgCat.baseChange (K := S) H)) (proj S H)).trans ?_
  have tower := (CommHopfAlgCat.baseChangeTowerIso (E := S) R T H).inv
    |>.commHopfAlgCatOpEquivAffineGroupSchemeCat_functor_map_hom_hom_hom_left
  refine Eq.trans ?_ (congrArg₂ (fun a b ↦ a ≫ b)
    (tower.trans (eq_conj_eqToHom _).symm) (proj T H)).symm
  refine Eq.trans ?_ (Spec.map_comp _ _)
  refine (Spec.map_comp _ _).symm.trans ?_
  apply congrArg Spec.map
  ext x
  exact (CommHopfAlgCat.baseChangeTowerIso_inv_apply (E := S) R T H 1 x).symm

end TauCeti.AffineGroupSchemeCat
