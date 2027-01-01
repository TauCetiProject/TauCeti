/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.CartierDuality.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Tower
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree
import all TauCeti.Algebra.HopfAlgebra.FiniteDual.CartierDuality.BaseChange

/-!
# Cartier duality commutes with base change

Pullback along `Spec S ⟶ Spec R` preserves finite local freeness and commutativity, so it acts
on the category where Cartier duality lives, and it commutes with Cartier duality: the Cartier
dual of a base-changed group scheme is the base change of the Cartier dual.

Everything is transported from the coordinate Hopf algebras, where the corresponding statement is
`TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso`, itself a repackaging of
`TauCeti.ConvolutionDual.baseChangeBialgEquiv`.

## Main declarations

* `TauCeti.finiteLocallyFreeCommAffineGroupSchemeProperty_baseChange`: pullback preserves finite
  local freeness and commutativity.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor`: pullback of finite
  locally free commutative affine group schemes along `Spec S ⟶ Spec R`.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecBaseChangeNatIso`: base change of
  a Hopf spectrum is the Hopf spectrum of the scalar-extended coordinate Hopf algebra.
  `hopfSpecBaseChangeNatIso_inv_app_hom` describes the inverse on affine group schemes.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeNatIso`: the
  coordinate Hopf algebra of a base change is the scalar extension of the coordinate Hopf
  algebra.
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeNatIso` and its
  objectwise form `cartierDualBaseChangeIso`: Cartier duality commutes with base change,
  identified with the Hopf-level `baseChangeDualIso` by `cartierDualBaseChangeIso_hom`.
* `baseChangeFunctorTowerIso` identifies successive pullbacks with direct pullback.
  `baseChangeFunctorTowerIso_inv_app_hom_hom` computes its inverse on group objects,
  and `coordinateHopfAlgebraBaseChangeIso_hom_op` describes the coordinate map on spectra.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), Section 11.c, with Aside 11.17 for a base ring.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace TauCeti

universe u

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

open FiniteLocallyFreeCommAffineGroupSchemeCat in
/-- Pullback along `Spec S ⟶ Spec R` preserves finite local freeness and commutativity, so it
restricts to the category where Cartier duality lives. No hypothesis beyond commutativity of the
two rings is needed: finiteness, flatness and local finite presentation are all stable under
base change. -/
theorem finiteLocallyFreeCommAffineGroupSchemeProperty_baseChange
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)
      ((AffineGroupSchemeCat.baseChangeFunctor
        (CommRingCat.ofHom (algebraMap R S))).obj
          ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.obj G)) := by
  have hbase :
      finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)
        ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of S)).functor.obj
          (op (CommHopfAlgCat.baseChange (K := S)
            ((finiteLocallyFreeBicommutativeHopfAlgProperty R).ι.obj
              (coordinateHopfAlgebra R G))))) := by
    refine (ObjectProperty.prop_inverseImage_iff _
      (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of S)).functor _).mp ?_
    rw [finiteLocallyFreeCommAffineGroupSchemeProperty_inverseImage S]
    exact finiteLocallyFreeBicommutativeHopfAlgProperty_baseChange R S (coordinateHopfAlgebra R G)
  refine (finiteLocallyFreeCommAffineGroupSchemeProperty
    (CommRingCat.of S)).prop_of_iso ?_ hbase
  refine (AffineGroupSchemeCat.hopfSpecBaseChangeIso (R := R) (S := S)
      ((finiteLocallyFreeBicommutativeHopfAlgProperty R).ι.obj (coordinateHopfAlgebra R G))).symm ≪≫
    (AffineGroupSchemeCat.baseChangeFunctor
      (CommRingCat.ofHom (algebraMap R S))).mapIso ?_
  exact hopfSpecCoordinateHopfAlgebraIso R G

namespace FiniteLocallyFreeCommAffineGroupSchemeCat

/-- Pullback of finite locally free commutative affine group schemes along `Spec S ⟶ Spec R`. -/
noncomputable def baseChangeFunctor :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) ⥤
      FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of S) :=
  (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).lift
    ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
      AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R S)))
    (finiteLocallyFreeCommAffineGroupSchemeProperty_baseChange R S)

/-- Forgetting the finiteness and commutativity conditions recovers affine pullback. -/
@[simp]
theorem baseChangeFunctor_obj_obj
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((baseChangeFunctor R S).obj G).obj =
      AffineGroupSchemeCat.baseChange (CommRingCat.ofHom (algebraMap R S)) G.obj := by
  simp only [baseChangeFunctor, ObjectProperty.lift_obj_obj, Functor.comp_obj,
    ObjectProperty.ι_obj, AffineGroupSchemeCat.baseChangeFunctor_obj]

/-- On group objects, scalar extension is pullback along the map of spectra. -/
theorem baseChangeFunctor_obj_obj_obj
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((baseChangeFunctor R S).obj G).obj.obj =
      (Over.pullback (Spec.algebraMap R S)).mapGrp.obj G.obj.obj := by
  rw [baseChangeFunctor_obj_obj, AffineGroupSchemeCat.baseChange_obj]

variable {R} in
private theorem baseChangeFunctor_map_hom
    {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ H) :
    ((baseChangeFunctor R S).map f).hom =
      (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R S))).map f.hom := by
  simp only [baseChangeFunctor, ObjectProperty.lift_map, ObjectProperty.homMk_hom,
    Functor.comp_map, ObjectProperty.ι_map]

/-- On group homomorphisms, scalar extension acts by pullback along the map of spectra. -/
@[simp]
theorem baseChangeFunctor_map_hom_hom
    {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ H) :
    ((baseChangeFunctor R S).map f).hom.hom =
      eqToHom (baseChangeFunctor_obj_obj_obj R S G) ≫
        (Over.pullback (Spec.algebraMap R S)).mapGrp.map f.hom.hom ≫
        eqToHom (baseChangeFunctor_obj_obj_obj R S H).symm := by
  rw [baseChangeFunctor_map_hom, AffineGroupSchemeCat.baseChangeFunctor_map,
    AffineGroupSchemeCat.hom_baseChangeMap]
  -- Both full subcategory lifts retain the chosen pullbacks, so the transports are reflexive.
  exact eq_conj_eqToHom _

section Tower

variable (T : Type u) [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

omit [Algebra R T] [IsScalarTower R S T] in
/-- The group object after two scalar extensions is the iterated pullback. -/
theorem baseChangeFunctor_comp_obj_obj_obj
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((baseChangeFunctor R S ⋙ baseChangeFunctor S T).obj G).obj.obj =
      (Over.pullback (Spec.algebraMap S T)).mapGrp.obj
        ((Over.pullback (Spec.algebraMap R S)).mapGrp.obj G.obj.obj) := by
  simp only [Functor.comp_obj, baseChangeFunctor_obj_obj_obj]

/-- Pulling back in stages along a tower of rings agrees with direct pullback. -/
noncomputable def baseChangeFunctorTowerIso :
    baseChangeFunctor R S ⋙ baseChangeFunctor S T ≅ baseChangeFunctor R T :=
  NatIso.ofComponents (fun G => ObjectProperty.isoMk _
    ((AffineGroupSchemeCat.baseChangeFunctorTowerIso R S T).app G.obj))
    -- The full subcategory lift retains the ambient pullback maps definitionally.
    fun f => ObjectProperty.hom_ext _
      ((AffineGroupSchemeCat.baseChangeFunctorTowerIso R S T).hom.naturality f.hom)

/-- The forward component is the comparison of pullbacks of group objects. -/
@[simp]
theorem baseChangeFunctorTowerIso_hom_app_hom_hom
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((baseChangeFunctorTowerIso R S T).hom.app G).hom.hom =
      eqToHom (baseChangeFunctor_comp_obj_obj_obj R S T G) ≫
      (Over.mapGrpPullbackCompOfEq _ (Spec.algebraMap_comp_algebraMap R S T)).hom.app G.obj.obj ≫
      eqToHom (baseChangeFunctor_obj_obj_obj R T G).symm := by
  simp only [baseChangeFunctorTowerIso, NatIso.ofComponents_hom_app, ObjectProperty.isoMk,
    ObjectProperty.homMk, Iso.app_hom]
  -- The lift uses the same direct and iterated pullbacks, so both transports are reflexive.
  exact (AffineGroupSchemeCat.baseChangeFunctorTowerIso_hom_app_hom R S T G.obj).trans
    (eq_conj_eqToHom _)

/-- The inverse component is the comparison of pullbacks of group objects. -/
@[simp]
theorem baseChangeFunctorTowerIso_inv_app_hom_hom
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((baseChangeFunctorTowerIso R S T).inv.app G).hom.hom =
      eqToHom (baseChangeFunctor_obj_obj_obj R T G) ≫
      (Over.mapGrpPullbackCompOfEq _ (Spec.algebraMap_comp_algebraMap R S T)).inv.app G.obj.obj ≫
      eqToHom (baseChangeFunctor_comp_obj_obj_obj R S T G).symm := by
  simp only [baseChangeFunctorTowerIso, NatIso.ofComponents_inv_app, ObjectProperty.isoMk,
    ObjectProperty.homMk, Iso.app_inv]
  -- The lift uses the same direct and iterated pullbacks, so both transports are reflexive.
  exact (AffineGroupSchemeCat.baseChangeFunctorTowerIso_inv_app_hom R S T G.obj).trans
    (eq_conj_eqToHom _)

end Tower

/-- Forgetting finite local freeness and commutativity turns the restricted base change into
scheme-theoretic pullback. -/
noncomputable def baseChangeFunctorCompιIso :
    baseChangeFunctor R S ⋙
        (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).ι ≅
      (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
        AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R S)) :=
  (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).liftCompιIso _ _

/-- **Base change of a Hopf spectrum is the Hopf spectrum of the scalar-extended coordinate Hopf
algebra**, restricted to finite locally free commutative objects. -/
noncomputable def hopfSpecBaseChangeNatIso :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).functor ⋙ baseChangeFunctor R S ≅
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S).op ⋙
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).functor :=
  Functor.fullyFaithfulCancelRight
    (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).ι <|
    Functor.isoWhiskerLeft
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor (baseChangeFunctorCompιIso R S) ≪≫
      Functor.isoWhiskerRight (functorCompFullSubcategoryιIso R)
        (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R S))) ≪≫
      Functor.isoWhiskerLeft
        (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).op
        (AffineGroupSchemeCat.hopfSpecBaseChangeNatIso (R := R) (S := S)) ≪≫
      Functor.isoWhiskerRight
        (NatIso.op (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctorCompιIso R S))
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of S)).functor ≪≫
      (Functor.isoWhiskerLeft
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S).op
        (functorCompFullSubcategoryιIso S)).symm

variable {R} in
/-- Forgetting the finite locally free and commutativity conditions recovers the inverse
base change comparison in the ambient category of affine group schemes. -/
@[simp]
theorem hopfSpecBaseChangeNatIso_inv_app_hom
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    ((hopfSpecBaseChangeNatIso R S).inv.app (op H)).hom =
      (functorCompFullSubcategoryιIso S).hom.app
          (op (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S H)) ≫
        (AffineGroupSchemeCat.hopfSpecBaseChangeIso (S := S) H.obj).inv ≫
        AffineGroupSchemeCat.baseChangeMap (CommRingCat.ofHom (algebraMap R S))
          ((functorCompFullSubcategoryιIso R).inv.app (op H)) ≫
        eqToHom (baseChangeFunctor_obj_obj R S _).symm := by
  rw [← (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).ι_map]
  rw [hopfSpecBaseChangeNatIso, Functor.fullyFaithfulCancelRight_inv_app, Functor.map_preimage]
  -- Project the inverse whiskerings, keeping the mapped identity for cancellation.
  simp only [Iso.trans_inv, NatTrans.comp_app, Category.assoc]
  dsimp
  simp only [NatIso.op_inv, NatTrans.op_app, unop_op,
    AffineGroupSchemeCat.hopfSpecBaseChangeNatIso_inv_app]
  -- Both full subcategory lifts have identity inclusion comparisons.
  simp only [FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctorCompιIso,
    baseChangeFunctorCompιIso, ObjectProperty.liftCompιIso, Iso.refl_inv,
    NatTrans.id_app, AffineGroupSchemeCat.baseChangeFunctor_map]
  -- The target transport is reflexive because the lift keeps the chosen affine pullback.
  refine congrArg (_ ≫ ·) ?_
  exact (congrArg (· ≫ _) ((commHopfAlgCatOpEquivAffineGroupSchemeCat
    (CommRingCat.of S)).functor.map_id (op (CommHopfAlgCat.baseChange (K := S) H.obj)))).trans
      (Category.id_comp _)

/-- The `rightOp` form of `hopfSpecBaseChangeNatIso`, comparing the two ways of passing from a
coordinate Hopf algebra over `R` to a group scheme over `S`. It exists only to transport
`hopfSpecBaseChangeNatIso` across the Hopf-spectrum equivalence in the shape
`coordinateHopfAlgebraBaseChangeNatIso` needs. -/
private noncomputable def rightOpHopfSpecBaseChangeNatIso :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.functor ⋙ (baseChangeFunctor R S).op ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S ⋙
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).rightOp.functor :=
  NatIso.ofComponents (fun H => ((hopfSpecBaseChangeNatIso R S).app (op H)).symm.op)
    fun f => Quiver.Hom.unop_inj ((hopfSpecBaseChangeNatIso R S).inv.naturality f.op).symm

/-- **The coordinate Hopf algebra of a base-changed group scheme is the scalar extension of its
coordinate Hopf algebra**, naturally in the group scheme. -/
noncomputable def coordinateHopfAlgebraBaseChangeNatIso :
    (baseChangeFunctor R S).op ⋙
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).rightOp.inverse ≅
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse ⋙
        FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S :=
  Functor.isoWhiskerRight
      (Functor.isoWhiskerRight
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.counitIso.symm (baseChangeFunctor R S).op)
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        S).rightOp.inverse ≪≫
    Functor.isoWhiskerLeft
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse
      (Functor.isoWhiskerRight (rightOpHopfSpecBaseChangeNatIso R S)
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).rightOp.inverse) ≪≫
    Functor.isoWhiskerLeft
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse ⋙
        FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S)
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        S).rightOp.unitIso.symm

/-- **Cartier duality commutes with base change**, naturally in the group scheme. -/
noncomputable def cartierDualBaseChangeNatIso :
    (baseChangeFunctor R S).op ⋙ cartierDualFunctor S ≅
      cartierDualFunctor R ⋙ baseChangeFunctor R S :=
  Functor.isoWhiskerRight (coordinateHopfAlgebraBaseChangeNatIso R S)
      ((FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := S)).rightOp ⋙
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).functor) ≪≫
    Functor.isoWhiskerLeft
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse
      (Functor.isoWhiskerRight
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualNatIso R S).symm
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).functor) ≪≫
    Functor.isoWhiskerLeft
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse ⋙
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := R)).rightOp)
      (hopfSpecBaseChangeNatIso R S).symm

variable {R}

/-- The coordinate Hopf algebra of a base-changed group scheme is the scalar extension of its
coordinate Hopf algebra. -/
noncomputable abbrev coordinateHopfAlgebraBaseChangeIso
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    coordinateHopfAlgebra S ((baseChangeFunctor R S).obj G) ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S (coordinateHopfAlgebra R G) :=
  (coordinateHopfAlgebraBaseChangeNatIso R S).app (op G)

open TauCeti renaming
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat → E in
/-- On spectra the coordinate comparison is obtained from the base change of the
counit and the Hopf spectrum comparison. -/
theorem coordinateHopfAlgebraBaseChangeIso_hom_op
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (E S).functor.map (coordinateHopfAlgebraBaseChangeIso S G).hom.op =
      (hopfSpecBaseChangeNatIso R S).inv.app (op (coordinateHopfAlgebra R G)) ≫
        (baseChangeFunctor R S).map ((E R).counit.app G) ≫
        (E S).counitInv.app ((baseChangeFunctor R S).obj G) := by
  rw [coordinateHopfAlgebraBaseChangeIso, Iso.app_hom, coordinateHopfAlgebraBaseChangeNatIso]
  -- Project the whiskerings before passing back through the opposite equivalence.
  dsimp [rightOpHopfSpecBaseChangeNatIso]
  simp only [Equivalence.rightOp_unitIso_inv_app, Equivalence.rightOp_counitIso_inv_app,
    ← unop_comp, Category.assoc]
  refine ((E S).functor.congr_map (Quiver.Hom.op_unop _)).trans ?_
  rw [Functor.map_comp, ← Functor.map_comp (E S).inverse, Equivalence.fun_inv_map]
  exact ((E S).functor_unit_comp_assoc _ _).trans (Category.assoc _ _ _)

/-- **Cartier duality commutes with base change**: the Cartier dual of a base-changed finite
locally free commutative affine group scheme is the base change of its Cartier dual. -/
noncomputable abbrev cartierDualBaseChangeIso
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    cartierDual S ((baseChangeFunctor R S).obj G) ≅
      (baseChangeFunctor R S).obj (cartierDual R G) :=
  (cartierDualBaseChangeNatIso R S).app (op G)

variable {S} in
/-- The Cartier base-change comparison is natural in the affine group scheme. -/
@[reassoc]
theorem cartierDualBaseChangeIso_hom_naturality
    {A B : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (a : A ⟶ B) :
    (cartierDualBaseChangeIso S B).hom ≫
        (baseChangeFunctor R S).map ((cartierDualFunctor R).map a.op) =
      (cartierDualFunctor S).map ((baseChangeFunctor R S).map a).op ≫
        (cartierDualBaseChangeIso S A).hom :=
  ((cartierDualBaseChangeNatIso R S).hom.naturality a.op).symm

/-- **`cartierDualBaseChangeIso` is the Hopf-level comparison `baseChangeDualIso` transported by
`Spec`.** Reading the Cartier dual through its coordinate Hopf algebra, the comparison is finite
dualization of `coordinateHopfAlgebraBaseChangeIso` followed by `baseChangeDualIso`, and then the
Hopf-spectrum base-change comparison. This is the identification that lets coherences be proved
without unfolding the whiskered definition. -/
theorem cartierDualBaseChangeIso_hom
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (cartierDualBaseChangeIso S G).hom =
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
          (coordinateHopfAlgebraBaseChangeIso S G).hom).op ≫
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S
          (coordinateHopfAlgebra R G)).hom.op ≫
      ((hopfSpecBaseChangeNatIso R S).app
        (op (FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra R G)))).inv := by
  rw [← FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualNatIso_inv_app]
  rfl

end FiniteLocallyFreeCommAffineGroupSchemeCat

end TauCeti
