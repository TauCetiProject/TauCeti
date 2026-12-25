/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import all TauCeti.AlgebraicGeometry.Pullback.SpecMap
import all TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Pullback of affine group schemes over a tower of commutative rings

For a scalar tower `R → S → T`, `baseChangeFunctorTowerIso` identifies successive
pullbacks with direct pullback using `baseChangeFunctorCompIso` and the scalar tower
identity. Both directions act on group objects by the corresponding pullback comparisons.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AffineGroupSchemeCat

variable (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- Pullback in stages along a scalar tower agrees with direct pullback. -/
public noncomputable def baseChangeFunctorTowerIso :
    baseChangeFunctor (CommRingCat.ofHom (algebraMap R S)) ⋙
      baseChangeFunctor (CommRingCat.ofHom (algebraMap S T)) ≅
        baseChangeFunctor (CommRingCat.ofHom (algebraMap R T)) :=
  (baseChangeFunctorCompIso (CommRingCat.ofHom (algebraMap R S))
    (CommRingCat.ofHom (algebraMap S T))).symm ≪≫
      eqToIso (congrArg baseChangeFunctor (by
        rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]))

/-- The tower comparison acts on group objects by the pullback comparison. -/
@[simp]
public theorem baseChangeFunctorTowerIso_hom_app_hom
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    ((baseChangeFunctorTowerIso R S T).hom.app G).hom =
      (Over.mapGrpPullbackCompOfEq _ (Spec.algebraMap_comp_algebraMap R S T)).hom.app G.obj := by
  -- Keep the ring-map equality opaque while projecting the comparison. Otherwise
  -- reduction of the pullback along the composite exceeds the kernel budget.
  let f := CommRingCat.ofHom (algebraMap R S)
  let g := CommRingCat.ofHom (algebraMap S T)
  let k := CommRingCat.ofHom (algebraMap R T)
  have e : f ≫ g = k := by
    rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have ht : baseChangeFunctorTowerIso R S T =
      (baseChangeFunctorCompIso f g).symm ≪≫ eqToIso (congrArg baseChangeFunctor e) := by
    rfl
  rw [ht]
  suffices ∀ {d : CommRingCat.of R ⟶ CommRingCat.of T} (p : f ≫ g = d),
      (((baseChangeFunctorCompIso f g).symm ≪≫
        eqToIso (congrArg baseChangeFunctor p)).hom.app G).hom =
      (Over.mapGrpPullbackCompOfEq _ ((Spec.map_comp f g).symm.trans
        (congrArg Spec.map p))).hom.app G.obj from this e
  intro d p
  subst d
  rw [eqToIso_refl, Iso.trans_refl]
  apply Grp.hom_ext
  -- The inverse of pullbackSpecMapComp is the triangle comparison for Spec.map_comp.
  -- Both compose the inverse pullback comparison with transport along this equality.
  have slice : (TauCeti.AlgebraicGeometry.Over.pullbackSpecMapComp f g).inv =
      (Over.pullbackCompIsoOfEq (Spec.map_comp f g).symm).hom := by
    rw [TauCeti.AlgebraicGeometry.Over.pullbackSpecMapComp, Over.pullbackCompIsoOfEq,
      Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
  -- Project before specializing the triangle to avoid reducing the pullback of Spec.map.
  have proj {b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)}
      (h : Spec.map g ≫ Spec.map f = b) :
      ((Over.mapGrpPullbackCompOfEq _ h).hom.app G.obj).hom.hom =
        (Over.pullbackCompIsoOfEq h).hom.app G.obj.X :=
    Over.mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app _ h G.obj
  exact (baseChangeFunctorCompIso_inv_app_hom_hom_hom f g G).trans
    ((NatTrans.congr_app slice G.obj.X).trans (proj (Spec.map_comp f g).symm).symm)

/-- The inverse tower comparison acts by the inverse pullback comparison. -/
@[simp]
public theorem baseChangeFunctorTowerIso_inv_app_hom
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    ((baseChangeFunctorTowerIso R S T).inv.app G).hom =
      (Over.mapGrpPullbackCompOfEq _ (Spec.algebraMap_comp_algebraMap R S T)).inv.app G.obj :=
  (Iso.inv_eq_inv ((affineGroupSchemeProperty (CommRingCat.of T)).ι.mapIso
    ((baseChangeFunctorTowerIso R S T).app G))
    ((Over.mapGrpPullbackCompOfEq _ (Spec.algebraMap_comp_algebraMap R S T)).app G.obj)).mpr
      (baseChangeFunctorTowerIso_hom_app_hom R S T G)

end TauCeti.AffineGroupSchemeCat
