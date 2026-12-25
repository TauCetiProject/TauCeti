/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.FixedRank
public import TauCeti.AlgebraicGeometry.LineBundle.PicardGroupoid.Pseudofunctor
public import TauCeti.CategoryTheory.Core
public import TauCeti.CategoryTheory.Sites.Descent.Mapping.Basic
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# The stack of vector bundles of rank `n` on a scheme over a base

Let `X` be a scheme over `B`. The pseudofunctor `TauCeti.AlgebraicGeometry.vectorBundleStack n X`
sends a scheme `T` over `B` to the groupoid of vector bundles of rank `n` on `T ×_B X` and their
isomorphisms. It is usually denoted `Bun_n(X/B)`, or `Bun_n` if `X` is a fixed curve over a
field `B`, and it is the mapping stack from `X` to the stack of vector bundles of rank `n`. It is a
stack in groupoids for the fpqc and fppf topologies on schemes over `B`; nothing is assumed about
`X`. Algebraicity, which needs `X` to be proper and flat over `B`, is not treated here.

## Main declarations

* `TauCeti.AlgebraicGeometry.vectorBundleStack n X`: the stack of vector bundles of rank `n` on `X`.
* `TauCeti.AlgebraicGeometry.vectorBundleStack.isStack_fpqcTopology`,
  `TauCeti.AlgebraicGeometry.vectorBundleStack.isStack_fppfTopology`: it is a stack.
* `TauCeti.AlgebraicGeometry.vectorBundleStack.objEquiv`: its fibre over `T` is the groupoid of
  finite locally free sheaves of rank `n` on `T ×_B X`. Base change in `T` is pullback of sheaves
  (`TauCeti.AlgebraicGeometry.vectorBundleStack.mapObjEquivIso`), and so is restriction along a
  morphism `N ⟶ X` (`TauCeti.AlgebraicGeometry.vectorBundleStack.mappingRestrictObjEquivIso`). Both
  comparisons respect identities and composites, for instance
  `TauCeti.AlgebraicGeometry.vectorBundleStack.mapObjEquivIso_comp`.
* `TauCeti.AlgebraicGeometry.vectorBundleStack.autMulEquiv`: the automorphism group of a point is
  the automorphism group of the vector bundle.
* `TauCeti.AlgebraicGeometry.vectorBundleStack_one`: for `n = 1` it is the Picard stack of `X`. The
  automorphism group of a point over `T` is then the group of global units of `T ×_B X`
  (`TauCeti.AlgebraicGeometry.vectorBundleStack.unitsGlobalSectionsMulEquivAut`).

The fibre equivalence and its pullback comparisons follow those of the Picard pseudofunctor in
`TauCeti.AlgebraicGeometry.LineBundle.PicardGroupoid.Pseudofunctor`, by Axel Delaval, Jie Xu and
Shitan Xu.

## References

* Jochen Heinloth, *Uniformization of 𝒢-bundles*, Math. Ann. 347 (2010), 499–528, for `Bun_𝒢` on a
  curve.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable (n : ℕ) {B : Scheme.{u}}

/-- The stack `Bun_n(X/B)` of vector bundles of rank `n` on a scheme `X` over `B`. Its fibre over a
scheme `T` over `B` is the groupoid of vector bundles of rank `n` on `T ×_B X` and their
isomorphisms. It abbreviates a mapping stack, so the API of `CategoryTheory.Pseudofunctor.mapping`
applies. In particular a morphism `i : N ⟶ X` over `B` gives the restriction morphism
`Pseudofunctor.mappingRestrict _ i : vectorBundleStack n X ⟶ vectorBundleStack n N`. -/
noncomputable abbrev vectorBundleStack (X : Over B) :
    LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Pseudofunctor.mapping (Descent.vectorBundlePseudofunctor n).core X

/-- For vector bundles of rank one, `vectorBundleStack 1 X` is the Picard stack of `X`: its fibre
over `T` is the groupoid of line bundles on `T ×_B X`. -/
theorem vectorBundleStack_one (X : Over B) :
    vectorBundleStack 1 X = Pseudofunctor.mapping picardGroupoidPseudofunctor X := by
  rw [vectorBundleStack, Descent.vectorBundlePseudofunctor_one, picardGroupoidPseudofunctor_def]

section Core

/-! ### Pullback along a morphism equal to an identity or a composite

The morphism of fibre products induced by an identity or a composite is an identity or a composite
only up to a propositional equality, so the coherence laws of
`Descent.vectorBundlePseudofunctorCoreEquivPullbackIso` are used in the following form. -/

variable {W Y Z : Scheme.{u}}

/-- `Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_id` at a morphism equal to an
identity. -/
private lemma coreEquivPullbackIso_id (e : Z ⟶ Z) (he : e = 𝟙 Z)
    (E : (Descent.vectorBundlePseudofunctor n).core.obj (.mk (op Z))) :
    (Descent.vectorBundlePseudofunctorEquiv n Z).functor.core.map
        (((Descent.vectorBundlePseudofunctor n).core.mapId' e.op.toLoc
          (by rw [he]; rfl)).hom.toNatTrans.app E) =
      (Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n e).hom.app E ≫
        eqToHom (by rw [he, Functor.comp_obj]) ≫
        ((FiniteLocallyFreeSheaf.FixedRank.pullbackId Z n).core ≪≫ Functor.coreId _).hom.app
          ((Descent.vectorBundlePseudofunctorEquiv n Z).functor.core.obj E) := by
  subst he
  have hc : (Descent.vectorBundlePseudofunctor n).core.mapId' (𝟙 Z).op.toLoc rfl =
      (Descent.vectorBundlePseudofunctor n).core.mapId (.mk (op Z)) :=
    Pseudofunctor.mapId'_eq_mapId _ _
  rw [hc, eqToHom_refl, Category.id_comp]
  exact Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_id n Z E

/-- `Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_comp` at a morphism equal to a
composite. -/
private lemma coreEquivPullbackIso_comp (p : W ⟶ Y) (q : Y ⟶ Z) (r : W ⟶ Z) (hr : p ≫ q = r)
    (E : (Descent.vectorBundlePseudofunctor n).core.obj (.mk (op Z))) :
    (Descent.vectorBundlePseudofunctorEquiv n W).functor.core.map
        (((Descent.vectorBundlePseudofunctor n).core.mapComp' q.op.toLoc p.op.toLoc r.op.toLoc
          (by rw [← hr]; rfl)).hom.toNatTrans.app E) ≫
      (Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n p).hom.app
        (((Descent.vectorBundlePseudofunctor n).core.map q.op.toLoc).toFunctor.obj E) ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullback p).core.map
        ((Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n q).hom.app E) =
    (Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n r).hom.app E ≫
      eqToHom (by rw [hr, Functor.comp_obj]) ≫
      ((Functor.coreComp _ _).symm ≪≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackComp p q).core).inv.app
          ((Descent.vectorBundlePseudofunctorEquiv n Z).functor.core.obj E) := by
  subst hr
  have hc : (Descent.vectorBundlePseudofunctor n).core.mapComp' q.op.toLoc p.op.toLoc
      (p ≫ q).op.toLoc rfl =
        (Descent.vectorBundlePseudofunctor n).core.mapComp q.op.toLoc p.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  rw [hc, eqToHom_refl, Category.id_comp]
  exact Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_comp n p q E

end Core

namespace vectorBundleStack

/-- The fibres of the stack of vector bundles of rank `n` on `X` are groupoids. This is not an
instance, because instance search already finds it. -/
theorem isGroupoid_obj (X : Over B) (T : LocallyDiscrete (Over B)ᵒᵖ) :
    IsGroupoid ((vectorBundleStack n X).obj T) :=
  inferInstance

/-- **Vector bundles of rank `n` on `X` form an fpqc stack over `B`.** This is not an instance,
because instance search already finds it. -/
theorem isStack_fpqcTopology (X : Over B) :
    (vectorBundleStack n X).IsStack (Scheme.fpqcTopology.over B) :=
  inferInstance

/-- **Vector bundles of rank `n` on `X` form an fppf stack over `B`.** This is not an instance,
because instance search already finds it. -/
theorem isStack_fppfTopology (X : Over B) :
    (vectorBundleStack n X).IsStack (Scheme.fppfTopology.over B) :=
  inferInstance

/-- The fibre of the stack of vector bundles of rank `n` on `X` over `T` is the groupoid of finite
locally free sheaves of rank `n` on `T ×_B X`. -/
-- The morphism equations of both directions use the object maps of the equivalence in their types.
@[expose]
noncomputable def objEquiv (X T : Over B) :
    (vectorBundleStack n X).obj (.mk (op T)) ≌
      Core (FiniteLocallyFreeSheaf.FixedRank (pullback T.hom X.hom) n) :=
  (Descent.vectorBundlePseudofunctorEquiv n _).core

/-! By definition the fibre of the stack over `T` is the core of the fibre of
`Descent.vectorBundlePseudofunctor n` over `T ×_B X`, base change and restriction act by its maps
along morphisms of fibre products, and `objEquiv` is the core of
`Descent.vectorBundlePseudofunctorEquiv`. So the statements below about `objEquiv` are those about
the latter equivalence. -/

/-- The fibre equivalence does not change the underlying module. -/
@[simp]
lemma objEquiv_functor_obj_of_obj_obj (X T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    ((objEquiv n X T).functor.obj E).of.obj.obj = E.of.obj.obj :=
  Descent.vectorBundlePseudofunctorEquiv_functor_obj_obj_obj n _ E.of

/-- The fibre equivalence does not change the underlying morphism of modules. -/
@[simp]
lemma objEquiv_functor_map_iso_hom_hom_hom (X T : Over B)
    {E E' : (vectorBundleStack n X).obj (.mk (op T))} (φ : E ⟶ E') :
    ((objEquiv n X T).functor.map φ).iso.hom.hom.hom = φ.iso.hom.hom.hom :=
  Descent.vectorBundlePseudofunctorEquiv_functor_map_hom_hom n _ φ.iso.hom

/-- The inverse fibre equivalence does not change the underlying module. -/
@[simp]
lemma objEquiv_inverse_obj_of_obj_obj (X T : Over B)
    (E : Core (FiniteLocallyFreeSheaf.FixedRank (pullback T.hom X.hom) n)) :
    ((objEquiv n X T).inverse.obj E).of.obj.obj = E.of.obj.obj :=
  Descent.vectorBundlePseudofunctorEquiv_inverse_obj_obj_obj n _ E.of

/-- The inverse fibre equivalence does not change the underlying morphism of modules. -/
@[simp]
lemma objEquiv_inverse_map_iso_hom_hom_hom (X T : Over B)
    {E E' : Core (FiniteLocallyFreeSheaf.FixedRank (pullback T.hom X.hom) n)} (φ : E ⟶ E') :
    ((objEquiv n X T).inverse.map φ).iso.hom.hom.hom = φ.iso.hom.hom.hom :=
  Descent.vectorBundlePseudofunctorEquiv_inverse_map_hom_hom n _ φ.iso.hom

/-- The fibre equivalences take base change of points along `g : T' ⟶ T` to pullback of vector
bundles along `T' ×_B X ⟶ T ×_B X`, on objects. -/
lemma objEquiv_functor_obj_map_obj (X : Over B) {T T' : Over B} (g : T' ⟶ T)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (objEquiv n X T').functor.obj (((vectorBundleStack n X).map g.op.toLoc).toFunctor.obj E) =
      (FiniteLocallyFreeSheaf.FixedRank.pullback
        (((Over.fiberProduct B).obj X).map g)).core.obj ((objEquiv n X T).functor.obj E) :=
  Descent.vectorBundlePseudofunctorEquiv_functor_core_obj_map_obj n _ E

/-- Base change of points along `g : T' ⟶ T` is pullback of vector bundles along
`T' ×_B X ⟶ T ×_B X`. -/
noncomputable def mapObjEquivIso (X : Over B) {T T' : Over B} (g : T' ⟶ T) :
    ((vectorBundleStack n X).map g.op.toLoc).toFunctor ⋙ (objEquiv n X T').functor ≅
      (objEquiv n X T).functor ⋙
        (FiniteLocallyFreeSheaf.FixedRank.pullback
          (((Over.fiberProduct B).obj X).map g)).core :=
  Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n _

/-- The base change comparison is an equality of underlying modules. -/
@[simp]
lemma mapObjEquivIso_hom_app (X : Over B) {T T' : Over B} (g : T' ⟶ T)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (mapObjEquivIso n X g).hom.app E = eqToHom (objEquiv_functor_obj_map_obj n X g E) :=
  Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app n _ E

/-- The inverse base change comparison is an equality of underlying modules. -/
@[simp]
lemma mapObjEquivIso_inv_app (X : Over B) {T T' : Over B} (g : T' ⟶ T)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (mapObjEquivIso n X g).inv.app E = eqToHom (objEquiv_functor_obj_map_obj n X g E).symm :=
  Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_inv_app n _ E

/-- The base change comparison identifies the unit comparison of the stack of vector bundles of
rank `n` on `X` with that of pullback of vector bundles. The middle factor is the equality of the
base change of `𝟙 T` with the identity of `T ×_B X`. -/
theorem mapObjEquivIso_id (X T : Over B) (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (objEquiv n X T).functor.map
        (((vectorBundleStack n X).mapId (.mk (op T))).hom.toNatTrans.app E) =
      (mapObjEquivIso n X (𝟙 T)).hom.app E ≫
        eqToHom (congrArg (fun p ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback p).core.obj
          ((objEquiv n X T).functor.obj E)) (((Over.fiberProduct B).obj X).map_id T)) ≫
        ((FiniteLocallyFreeSheaf.FixedRank.pullbackId (pullback T.hom X.hom) n).core ≪≫
          Functor.coreId _).hom.app ((objEquiv n X T).functor.obj E) := by
  rw [Pseudofunctor.mapping_mapId]
  exact coreEquivPullbackIso_id n _ (((Over.fiberProduct B).obj X).map_id T) E

/-- The base change comparison identifies the composition comparisons of the stack of vector bundles
of rank `n` on `X` with those of pullback of vector bundles. The middle factor on the right is the
equality of the base change of `h ≫ g` with the composite of the base changes. -/
theorem mapObjEquivIso_comp (X : Over B) {T T' T'' : Over B} (h : T'' ⟶ T') (g : T' ⟶ T)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (objEquiv n X T'').functor.map
        (((vectorBundleStack n X).mapComp g.op.toLoc h.op.toLoc).hom.toNatTrans.app E) ≫
      (mapObjEquivIso n X h).hom.app (((vectorBundleStack n X).map g.op.toLoc).toFunctor.obj E) ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullback (((Over.fiberProduct B).obj X).map h)).core.map
        ((mapObjEquivIso n X g).hom.app E) =
    (mapObjEquivIso n X (h ≫ g)).hom.app E ≫
      eqToHom (congrArg (fun p ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback p).core.obj
          ((objEquiv n X T).functor.obj E)) (((Over.fiberProduct B).obj X).map_comp h g)) ≫
      ((Functor.coreComp _ _).symm ≪≫ (FiniteLocallyFreeSheaf.FixedRank.pullbackComp
        (((Over.fiberProduct B).obj X).map h) (((Over.fiberProduct B).obj X).map g)).core).inv.app
          ((objEquiv n X T).functor.obj E) := by
  rw [Pseudofunctor.mapping_mapComp]
  exact coreEquivPullbackIso_comp n _ _ _ (Functor.map_comp _ _ _).symm E

/-- Over `T`, the fibre equivalences take restriction along `i : N ⟶ X` to pullback of vector
bundles along `T ×_B N ⟶ T ×_B X`, on objects. -/
lemma objEquiv_functor_obj_mappingRestrict_obj {N X : Over B} (i : N ⟶ X) (T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (objEquiv n N T).functor.obj
        (((Pseudofunctor.mappingRestrict (Descent.vectorBundlePseudofunctor n).core i).app
          (.mk (op T))).toFunctor.obj E) =
      (FiniteLocallyFreeSheaf.FixedRank.pullback
        (((Over.fiberProduct B).map i).app T)).core.obj ((objEquiv n X T).functor.obj E) :=
  Descent.vectorBundlePseudofunctorEquiv_functor_core_obj_map_obj n _ E

/-- Over `T`, restriction along a morphism `i : N ⟶ X` over `B` is pullback of vector bundles along
`T ×_B N ⟶ T ×_B X`. -/
noncomputable def mappingRestrictObjEquivIso {N X : Over B} (i : N ⟶ X) (T : Over B) :
    ((Pseudofunctor.mappingRestrict (Descent.vectorBundlePseudofunctor n).core i).app
        (.mk (op T))).toFunctor ⋙ (objEquiv n N T).functor ≅
      (objEquiv n X T).functor ⋙
        (FiniteLocallyFreeSheaf.FixedRank.pullback (((Over.fiberProduct B).map i).app T)).core :=
  Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n _

/-- The restriction comparison is an equality of underlying modules. -/
@[simp]
lemma mappingRestrictObjEquivIso_hom_app {N X : Over B} (i : N ⟶ X) (T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (mappingRestrictObjEquivIso n i T).hom.app E =
      eqToHom (objEquiv_functor_obj_mappingRestrict_obj n i T E) :=
  Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app n _ E

/-- The inverse restriction comparison is an equality of underlying modules. -/
@[simp]
lemma mappingRestrictObjEquivIso_inv_app {N X : Over B} (i : N ⟶ X) (T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (mappingRestrictObjEquivIso n i T).inv.app E =
      eqToHom (objEquiv_functor_obj_mappingRestrict_obj n i T E).symm :=
  Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_inv_app n _ E

/-- The restriction comparison identifies the unit comparison of restriction along the identity
of `X` with that of pullback of vector bundles. The middle factor is the equality of the morphism
induced by `𝟙 X` with the identity of `T ×_B X`. -/
theorem mappingRestrictObjEquivIso_id (X T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (objEquiv n X T).functor.map
        (((Pseudofunctor.mappingRestrictId (Descent.vectorBundlePseudofunctor n).core X).hom.as.app
          (.mk (op T))).toNatTrans.app E) =
      (mappingRestrictObjEquivIso n (𝟙 X) T).hom.app E ≫
        eqToHom (congrArg (fun p ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback p).core.obj
          ((objEquiv n X T).functor.obj E))
            (congrArg (NatTrans.app · T) ((Over.fiberProduct B).map_id X))) ≫
        ((FiniteLocallyFreeSheaf.FixedRank.pullbackId (pullback T.hom X.hom) n).core ≪≫
          Functor.coreId _).hom.app ((objEquiv n X T).functor.obj E) := by
  rw [Pseudofunctor.mappingRestrictId_hom_as_app]
  exact coreEquivPullbackIso_id n _ (congrArg (NatTrans.app · T) ((Over.fiberProduct B).map_id X)) E

/-- The restriction comparison identifies the composition comparisons of restriction along
`j : N' ⟶ N` and `i : N ⟶ X` with those of pullback of vector bundles. The middle factor on the
right is the equality of the morphism induced by `j ≫ i` with the composite of those induced by `j`
and `i`. -/
theorem mappingRestrictObjEquivIso_comp {N N' X : Over B} (j : N' ⟶ N) (i : N ⟶ X) (T : Over B)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (objEquiv n N' T).functor.map
        (((Pseudofunctor.mappingRestrictComp (Descent.vectorBundlePseudofunctor n).core j i (j ≫ i)
          rfl).hom.as.app (.mk (op T))).toNatTrans.app E) ≫
      (mappingRestrictObjEquivIso n j T).hom.app
        (((Pseudofunctor.mappingRestrict (Descent.vectorBundlePseudofunctor n).core i).app
          (.mk (op T))).toFunctor.obj E) ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullback (((Over.fiberProduct B).map j).app T)).core.map
        ((mappingRestrictObjEquivIso n i T).hom.app E) =
    (mappingRestrictObjEquivIso n (j ≫ i) T).hom.app E ≫
      eqToHom (congrArg (fun p ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback p).core.obj
          ((objEquiv n X T).functor.obj E))
            (congrArg (NatTrans.app · T) ((Over.fiberProduct B).map_comp j i))) ≫
      ((Functor.coreComp _ _).symm ≪≫ (FiniteLocallyFreeSheaf.FixedRank.pullbackComp
        (((Over.fiberProduct B).map j).app T) (((Over.fiberProduct B).map i).app T)).core).inv.app
          ((objEquiv n X T).functor.obj E) := by
  rw [Pseudofunctor.mappingRestrictComp_hom_as_app]
  exact coreEquivPullbackIso_comp n _ _ _ (by rw [Functor.map_comp, NatTrans.comp_app]) E

section Aut

variable {X T : Over B}

/-- The automorphism group of a point of the stack of vector bundles of rank `n` on `X` over `T` is
the automorphism group of the corresponding vector bundle on `T ×_B X`. -/
noncomputable def autMulEquiv (E : (vectorBundleStack n X).obj (.mk (op T))) :
    Aut E ≃* Aut ((objEquiv n X T).functor.obj E).of :=
  ((objEquiv n X T).fullyFaithfulFunctor.autMulEquivOfFullyFaithful E).trans (Core.autMulEquiv _)

/-- The automorphism of the vector bundle corresponding to an automorphism of a point is its image
under the fibre equivalence. -/
@[simp]
lemma autMulEquiv_apply_asIso (E : (vectorBundleStack n X).obj (.mk (op T))) (g : Aut E) :
    (autMulEquiv n E g).asIso = ((objEquiv n X T).functor.map g.asIso.hom).iso := by
  rw [autMulEquiv, MulEquiv.trans_apply, Core.autMulEquiv_apply_asIso,
    Functor.FullyFaithful.autMulEquivOfFullyFaithful_apply_asIso_hom]

/-- The automorphism of a point corresponding to an automorphism of the vector bundle is the same
morphism of modules. -/
@[simp]
lemma autMulEquiv_symm_apply_asIso_hom_iso_hom_hom_hom
    (E : (vectorBundleStack n X).obj (.mk (op T))) (g : Aut ((objEquiv n X T).functor.obj E).of) :
    ((autMulEquiv n E).symm g).asIso.hom.iso.hom.hom.hom = g.asIso.hom.hom.hom := by
  rw [← objEquiv_functor_map_iso_hom_hom_hom, ← autMulEquiv_apply_asIso, MulEquiv.apply_symm_apply]

/-- The automorphism group of a point of the stack of vector bundles of rank `n` on `X` over `T` is
the automorphism group of the module underlying the corresponding vector bundle on `T ×_B X`. -/
private noncomputable def autModuleMulEquiv (E : (vectorBundleStack n X).obj (.mk (op T))) :
    Aut E ≃* Aut ((objEquiv n X T).functor.obj E).of.obj.obj :=
  (autMulEquiv n E).trans (((ObjectProperty.fullyFaithfulι _).comp
    (ObjectProperty.fullyFaithfulι _)).autMulEquivOfFullyFaithful _)

/-- An automorphism of a point and its image under `autModuleMulEquiv` are the same morphism of
modules. -/
private lemma autModuleMulEquiv_apply_asIso_hom (E : (vectorBundleStack n X).obj (.mk (op T)))
    (g : Aut E) : (autModuleMulEquiv n E g).asIso.hom = g.asIso.hom.iso.hom.hom.hom := by
  rw [← objEquiv_functor_map_iso_hom_hom_hom, ← autMulEquiv_apply_asIso, autModuleMulEquiv,
    MulEquiv.trans_apply, Functor.FullyFaithful.autMulEquivOfFullyFaithful_apply_asIso_hom,
    Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.ι_map]

/-- **Automorphisms of points of the Picard stack.** The automorphism group of a point of
`vectorBundleStack 1 X` over `T` is the group of global units of `T ×_B X`, acting by
multiplication. -/
noncomputable def unitsGlobalSectionsMulEquivAut (E : (vectorBundleStack 1 X).obj (.mk (op T))) :
    Γ(pullback T.hom X.hom, ⊤)ˣ ≃* Aut E :=
  have : SheafOfModules.isInvertible _ ((objEquiv 1 X T).functor.obj E).of.obj.obj :=
    Scheme.Modules.isVectorBundleOfRank_one (X := pullback T.hom X.hom) ▸
      ((objEquiv 1 X T).functor.obj E).of.isVectorBundleOfRank_obj_obj
  (Scheme.Modules.unitsGlobalSectionsMulEquivAut _).trans (autModuleMulEquiv 1 E).symm

/-- The automorphism of a line bundle given by a global unit is multiplication by that unit. -/
@[simp]
lemma unitsGlobalSectionsMulEquivAut_apply_asIso_hom_iso_hom_hom_hom
    (E : (vectorBundleStack 1 X).obj (.mk (op T))) (r : Γ(pullback T.hom X.hom, ⊤)ˣ) :
    (unitsGlobalSectionsMulEquivAut E r).asIso.hom.iso.hom.hom.hom =
      Scheme.Modules.globalSectionsSmul (X := pullback T.hom X.hom) E.of.obj.obj r := by
  rw [← autModuleMulEquiv_apply_asIso_hom, unitsGlobalSectionsMulEquivAut, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom]
  -- The two sides are multiplication by `r` on modules that agree by definition, by
  -- `objEquiv_functor_obj_of_obj_obj`.
  rfl

/-- The automorphism of a line bundle is multiplication by the corresponding global unit. -/
@[simp]
lemma globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm
    (E : (vectorBundleStack 1 X).obj (.mk (op T))) (g : Aut E) :
    Scheme.Modules.globalSectionsSmul (X := pullback T.hom X.hom) E.of.obj.obj
      ((unitsGlobalSectionsMulEquivAut E).symm g) = g.asIso.hom.iso.hom.hom.hom := by
  rw [← unitsGlobalSectionsMulEquivAut_apply_asIso_hom_iso_hom_hom_hom, MulEquiv.apply_symm_apply]

end Aut

end vectorBundleStack

end TauCeti.AlgebraicGeometry
