/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.BaseChange
import all TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.BaseChange
import all TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree

/-!
# Coherence of affine Cartier duality under base change

For finite locally free commutative affine group schemes, the Cartier dual comparison
respects the pullback comparison `baseChangeFunctorTowerIso` by
`cartierDualBaseChangeIso_hom_comp`. It also respects inverse biduality by
`cartierDualBaseChangeIso_hom_map_cartierDualDualIso_inv`.

We transport the tower and evaluation laws for the finite dual through the equivalence
between affine group schemes and opposite Hopf algebras. The comparisons for Hopf spectra
and coordinate algebras respect towers by `hopfSpecBaseChangeNatIso_inv_comp` and
`coordinateHopfAlgebraBaseChangeIso_hom_comp`, respectively.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé VIIA, §3.3.
* B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*, (3.22)–(3.24).
-/

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

/-! ## Composition of affine base changes -/

namespace TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

open FiniteLocallyFreeBicommutativeHopfAlgCat (dual dualMap baseChange baseChangeMap
  baseChangeTowerIso baseChangeDualIso baseChangeMap_comp dualMap_comp)

open TauCeti renaming
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat → E

variable {R : Type u} (S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

-- Keep the source and target in objectwise form so that associativity and naturality
-- apply without unfolding the equivalence or the restriction to the full subcategory.
private noncomputable abbrev specInv (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (E S).functor.obj (op (baseChange S H)) ⟶
      (baseChangeFunctor R S).obj ((E R).functor.obj (op H)) :=
  (hopfSpecBaseChangeNatIso R S).inv.app (op H)

@[reassoc]
private theorem specInv_naturality
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : H ⟶ K) :
    (E S).functor.map (baseChangeMap S f).op ≫ specInv S H =
      specInv S K ≫
        (baseChangeFunctor R S).map ((E R).functor.map f.op) :=
  (hopfSpecBaseChangeNatIso R S).inv.naturality f.op

@[reassoc]
private theorem coordinateHopfAlgebraBaseChangeIso_hom_counit
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (E S).functor.map (coordinateHopfAlgebraBaseChangeIso S G).hom.op ≫
      (E S).counit.app ((baseChangeFunctor R S).obj G) =
        specInv S (coordinateHopfAlgebra R G) ≫
          (baseChangeFunctor R S).map ((E R).counit.app G) := by
  rw [coordinateHopfAlgebraBaseChangeIso_hom_op]
  -- The composite functors in the spectrum and counit components hide the objectwise
  -- endpoints of the coordinate map, so simp cannot match associativity here.
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (((baseChangeFunctor R S).map ((E R).counit.app G)) ≫ ·)
    ((E S).counitIso.inv_hom_id_app ((baseChangeFunctor R S).obj G))).trans (Category.comp_id _)

-- These identities use the chosen full subcategory lifts, whose object identifications
-- are reflexive. Keep them local to the passage to the ambient tower equation.
private theorem specMap_hom {A : Type u} [CommRing A]
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} A} (f : H ⟶ K) :
    ((E A).functor.map f.op).hom =
      (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of A)).functor.map f.hom.op :=
  (functor_map_hom A f).trans (eq_conj_eqToHom _).symm

private theorem specInv_hom (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (specInv S H).hom =
      (AffineGroupSchemeCat.hopfSpecBaseChangeIso (S := S) H.obj).inv := by
  rw [specInv, hopfSpecBaseChangeNatIso_inv_app_hom, ← AffineGroupSchemeCat.baseChangeFunctor_map]
  -- These transports are reflexive on the chosen full subcategory lifts.
  simp only [functorCompFullSubcategoryιIso_hom_app, functorCompFullSubcategoryιIso_inv_app]
  refine (Category.id_comp _).trans ?_
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
  refine (congrArg (_ ≫ ·) ((AffineGroupSchemeCat.baseChangeFunctor
    (CommRingCat.ofHom (algebraMap R S))).map_id _)).trans ?_
  exact Category.comp_id _

variable [Algebra S T] [Algebra R T] [IsScalarTower R S T]

private theorem baseChangeFunctorTowerIso_hom_app_hom
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((baseChangeFunctorTowerIso R S T).hom.app G).hom =
      (AffineGroupSchemeCat.baseChangeFunctorTowerIso R S T).hom.app G.obj := by
  simp only [baseChangeFunctorTowerIso, NatIso.ofComponents_hom_app, ObjectProperty.isoMk,
    ObjectProperty.homMk]
  -- The full subcategory lift retains the two pullbacks as its endpoints.
  exact Iso.app_hom (AffineGroupSchemeCat.baseChangeFunctorTowerIso R S T) G.obj

/-- The tower comparison on Hopf spectra is induced by the tensor comparison. -/
@[reassoc]
public theorem hopfSpecBaseChangeNatIso_inv_comp
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (hopfSpecBaseChangeNatIso S T).inv.app (op (baseChange S H)) ≫
      (baseChangeFunctor S T).map ((hopfSpecBaseChangeNatIso R S).inv.app (op H)) ≫
      (baseChangeFunctorTowerIso R S T).hom.app ((E R).functor.obj (op H)) =
        (E T).functor.map (baseChangeTowerIso S T H).inv.op ≫
          (hopfSpecBaseChangeNatIso R T).inv.app (op H) := by
  -- The implicit composite functors prevent comp_hom from matching. Use specInv to give
  -- each inverse component its objectwise source and target before projecting.
  change specInv T (baseChange S H) ≫ (baseChangeFunctor S T).map (specInv S H) ≫
      (baseChangeFunctorTowerIso R S T).hom.app ((E R).functor.obj (op H)) =
    (E T).functor.map (baseChangeTowerIso S T H).inv.op ≫ specInv T H
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, baseChangeFunctor_map_hom,
    specInv_hom, baseChangeFunctorTowerIso_hom_app_hom, specMap_hom,
    FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeTowerIso_inv_hom]
  have h := AffineGroupSchemeCat.hopfSpecBaseChangeNatIso_inv_comp S T H.obj
  simp only [AffineGroupSchemeCat.hopfSpecBaseChangeNatIso_inv_app, unop_op] at h
  exact h

/-- Coordinate base change commutes with the canonical identification of iterated
pullbacks. -/
@[reassoc]
public theorem coordinateHopfAlgebraBaseChangeIso_hom_comp
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    ((E T).inverse.map ((baseChangeFunctorTowerIso R S T).hom.app G)).unop ≫
      (coordinateHopfAlgebraBaseChangeIso T ((baseChangeFunctor R S).obj G)).hom ≫
      baseChangeMap T (coordinateHopfAlgebraBaseChangeIso S G).hom =
        (coordinateHopfAlgebraBaseChangeIso T G).hom ≫
          (baseChangeTowerIso S T (coordinateHopfAlgebra R G)).inv := by
  apply Quiver.Hom.op_inj
  apply (E T).functor.map_injective
  rw [← cancel_mono ((E T).counit.app ((baseChangeFunctor R T).obj G))]
  simp only [op_comp, Quiver.Hom.op_unop, Functor.map_comp, Category.assoc]
  rw [(E T).counit_naturality ((baseChangeFunctorTowerIso R S T).hom.app G)]
  rw [coordinateHopfAlgebraBaseChangeIso_hom_counit]
  simp only [Functor.comp_obj]
  rw [coordinateHopfAlgebraBaseChangeIso_hom_counit_assoc]
  rw [specInv_naturality_assoc, ← Functor.map_comp_assoc,
    coordinateHopfAlgebraBaseChangeIso_hom_counit,
    Functor.map_comp, Category.assoc]
  have hn := (baseChangeFunctorTowerIso R S T).hom.naturality ((E R).counit.app G)
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hn
  rw [hn]
  exact hopfSpecBaseChangeNatIso_inv_comp_assoc S T (coordinateHopfAlgebra R G)
    ((baseChangeFunctor R T).map ((E R).counit.app G))

private noncomputable def dualComparison
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    baseChange S (dual (coordinateHopfAlgebra R G)) ⟶
      dual (coordinateHopfAlgebra S ((baseChangeFunctor R S).obj G)) :=
  (baseChangeDualIso S (coordinateHopfAlgebra R G)).hom ≫
    dualMap (coordinateHopfAlgebraBaseChangeIso S G).hom

private theorem dualComparison_comp
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (baseChangeTowerIso S T (dual (coordinateHopfAlgebra R G))).inv ≫
      baseChangeMap T (dualComparison S G) ≫ dualComparison T ((baseChangeFunctor R S).obj G) ≫
      dualMap ((E T).inverse.map ((baseChangeFunctorTowerIso R S T).hom.app G)).unop =
        dualComparison T G := by
  simp only [dualComparison, baseChangeMap_comp, Category.assoc]
  have e := congrArg dualMap (coordinateHopfAlgebraBaseChangeIso_hom_comp S T G)
  simp only [dualMap_comp, Category.assoc] at e
  rw [FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso_hom_naturality_assoc, e]
  conv_rhs =>
    rw [← FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeTowerIso_inv_baseChangeDualIso_hom S]
  simp only [Category.assoc]

private theorem dualComparison_spec
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (cartierDualBaseChangeIso S G).hom =
      (E S).functor.map (dualComparison S G).op ≫ specInv S (dual (coordinateHopfAlgebra R G)) := by
  rw [cartierDualBaseChangeIso_hom, dualComparison, op_comp, Functor.map_comp, Category.assoc]
  rw [specInv, Iso.app_inv]

private theorem specInv_comp_map
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
    {K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} S} (f : baseChange S H ⟶ K) :
    specInv T K ≫ (baseChangeFunctor S T).map ((E S).functor.map f.op ≫ specInv S H) ≫
      (baseChangeFunctorTowerIso R S T).hom.app ((E R).functor.obj (op H)) =
        (E T).functor.map (baseChangeMap T f).op ≫
          (E T).functor.map (baseChangeTowerIso S T H).inv.op ≫ specInv T H := by
  rw [Functor.map_comp, Category.assoc, ← specInv_naturality_assoc]
  exact congrArg (fun g => (E T).functor.map (baseChangeMap T f).op ≫ g)
    (hopfSpecBaseChangeNatIso_inv_comp S T H)

/-- The base change comparison for the Cartier dual is compatible with composition.
The first factor dualizes the comparison of the two pullbacks of the original group. -/
@[reassoc]
public theorem cartierDualBaseChangeIso_hom_comp
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (cartierDualFunctor T).map ((baseChangeFunctorTowerIso R S T).hom.app G).op ≫
      (cartierDualBaseChangeIso T ((baseChangeFunctor R S).obj G)).hom ≫
      (baseChangeFunctor S T).map (cartierDualBaseChangeIso S G).hom ≫
      (baseChangeFunctorTowerIso R S T).hom.app (cartierDual R G) =
        (cartierDualBaseChangeIso T G).hom := by
  rw [cartierDualFunctor_map]
  simp only [dualComparison_spec]
  conv_rhs => rw [← dualComparison_comp S T G]
  simp only [op_comp, Functor.map_comp, Category.assoc]
  -- The implicit Cartier dual objects hide the spectra in specInv_comp_map from rw.
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (_ ≫ ·) (specInv_comp_map S T _ (dualComparison S G))

/-! ## Base change of inverse biduality -/

open FiniteLocallyFreeBicommutativeHopfAlgCat (evalIso)

variable (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))

private noncomputable abbrev coordEval :
    coordinateHopfAlgebra R G ⟶ dual (coordinateHopfAlgebra R (cartierDual R G)) :=
  (evalIso (coordinateHopfAlgebra R G)).hom ≫ dualMap (coordinateHopfAlgebraCartierDualIso R G).hom

private theorem coordinateHopfAlgebraCartierDualIso_hom_baseChange :
    (coordinateHopfAlgebraBaseChangeIso S (cartierDual R G)).hom ≫
        baseChangeMap S (coordinateHopfAlgebraCartierDualIso R G).hom ≫
          dualComparison S G =
      ((E S).inverse.map (cartierDualBaseChangeIso S G).hom).unop ≫
        (coordinateHopfAlgebraCartierDualIso S ((baseChangeFunctor R S).obj G)).hom := by
  apply Quiver.Hom.op_inj
  apply (E S).functor.map_injective
  rw [← cancel_mono ((E S).counit.app ((baseChangeFunctor R S).obj (cartierDual R G)))]
  simp only [op_comp, Quiver.Hom.op_unop, Functor.map_comp, Category.assoc]
  rw [coordinateHopfAlgebraBaseChangeIso_hom_counit S (cartierDual R G),
    specInv_naturality_assoc S (coordinateHopfAlgebraCartierDualIso R G).hom,
    ← Functor.map_comp (baseChangeFunctor R S),
    (E S).counit_naturality (cartierDualBaseChangeIso S G).hom]
  -- By cartierDual_eq the counits are evaluated on the spectra of the duals.
  simp only [coordinateHopfAlgebraCartierDualIso_hom]
  refine Eq.trans ?_ ((E S).functor_unit_comp_assoc
    (op (dual (coordinateHopfAlgebra S ((baseChangeFunctor R S).obj G))))
    (cartierDualBaseChangeIso S G).hom).symm
  refine Eq.trans ?_ (dualComparison_spec S G).symm
  refine congrArg (_ ≫ ·) ?_
  exact (congrArg (specInv S (dual (coordinateHopfAlgebra R G)) ≫ ·)
    (((baseChangeFunctor R S).congr_map
      ((E R).functor_unit_comp (op (dual (coordinateHopfAlgebra R G))))).trans
        ((baseChangeFunctor R S).map_id (cartierDual R G)))).trans (Category.comp_id _)

private theorem coordEval_baseChange :
    (coordinateHopfAlgebraBaseChangeIso S G).hom ≫
        baseChangeMap S (coordEval G) ≫ dualComparison S (cartierDual R G) =
      coordEval ((baseChangeFunctor R S).obj G) ≫
        dualMap ((E S).inverse.map (cartierDualBaseChangeIso S G).hom).unop := by
  rw [coordEval, baseChangeMap_comp, dualComparison, Category.assoc,
    FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso_hom_naturality_assoc,
    FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeMap_evalIso_hom_baseChangeDualIso_hom_assoc,
    FiniteLocallyFreeBicommutativeHopfAlgCat.evalIso_hom_naturality_assoc]
  have e := congrArg dualMap (coordinateHopfAlgebraCartierDualIso_hom_baseChange S G)
  simp only [dualComparison, dualMap_comp, Category.assoc] at e
  simp only [coordEval, Category.assoc, e]

private theorem spec_coordEval :
    ((E S).functor.map (dualComparison S (cartierDual R G)).op ≫
        specInv S (dual (coordinateHopfAlgebra R (cartierDual R G)))) ≫
      (baseChangeFunctor R S).map ((E R).functor.map (coordEval G).op ≫ (E R).counit.app G) =
    (E S).functor.map (dualMap ((E S).inverse.map (cartierDualBaseChangeIso S G).hom).unop).op ≫
      (E S).functor.map (coordEval ((baseChangeFunctor R S).obj G)).op ≫
        (E S).counit.app ((baseChangeFunctor R S).obj G) := by
  rw [Functor.map_comp (baseChangeFunctor R S), Category.assoc,
    ← specInv_naturality_assoc S (coordEval G), ← coordinateHopfAlgebraBaseChangeIso_hom_counit S G]
  have sq := (E S).functor.map_commSq (CommSq.mk (coordEval_baseChange S G)).op
  simpa only [op_comp, Functor.map_comp, Category.assoc] using
    sq.flip.w_assoc ((E S).counit.app ((baseChangeFunctor R S).obj G))

/-- Base change of inverse biduality. The comparison for the dual group and
the dual of the comparison for the original group give the same evaluation. -/
@[reassoc]
public theorem cartierDualBaseChangeIso_hom_map_cartierDualDualIso_inv :
    (cartierDualBaseChangeIso S (cartierDual R G)).hom ≫
        (baseChangeFunctor R S).map (cartierDualDualIso R G).inv =
      (cartierDualFunctor S).map (cartierDualBaseChangeIso S G).hom.op ≫
        (cartierDualDualIso S ((baseChangeFunctor R S).obj G)).inv := by
  rw [dualComparison_spec, cartierDualDualIso_inv, cartierDualDualIso_inv]
  rw [cartierDualFunctor_map]
  -- By cartierDual_eq the implicit Cartier dual objects are the Hopf spectra of the
  -- dual coordinate algebras. Rewriting the objects alone would change the types of the maps.
  exact spec_coordEval S G

end TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
