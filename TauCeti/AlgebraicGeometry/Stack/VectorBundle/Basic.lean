/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.FixedRank
public import TauCeti.AlgebraicGeometry.LineBundle.PicardGroupoid.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Over.Opens.Pullback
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
* `TauCeti.AlgebraicGeometry.vectorBundleStack.restrictOpens`: restriction to an open subscheme `V`
  of `X`. Over `T` it is restriction to the preimage of `V` in `T ×_B X`
  (`TauCeti.AlgebraicGeometry.vectorBundleStack.restrictOpensObjEquivIso`), so the morphisms between
  restrictions of points are the isomorphisms between vector bundles on that preimage
  (`TauCeti.AlgebraicGeometry.vectorBundleStack.restrictOpensHomEquiv`).
* `TauCeti.AlgebraicGeometry.vectorBundleStack.baseChangeObjEquiv`: for `S` over `B`, the fibre over
  `T ⟶ S` of the stack over `S` of vector bundles on `S ×_B X` is the groupoid of vector bundles on
  `T ×_B X`.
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
  exact Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_id' n _
    (((Over.fiberProduct B).obj X).map_id T) E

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
  exact Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_comp' n _ _ _
    (Functor.map_comp _ _ _).symm E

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
  exact Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_id' n _
    (congrArg (NatTrans.app · T) ((Over.fiberProduct B).map_id X)) E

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
  exact Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_comp' n _ _ _
    (by rw [Functor.map_comp, NatTrans.comp_app]) E

section Opens

variable {X : Over B} (T : Over B)

/-- Restriction of vector bundles on `X` to an open subscheme `V`, as a morphism of stacks. -/
noncomputable abbrev restrictOpens (V : X.left.Opens) :
    vectorBundleStack n X ⟶ vectorBundleStack n (Scheme.overOpens X V) :=
  Pseudofunctor.mappingRestrict _ (Scheme.overOpensι X V)

/-- Over `T`, restriction to an open subscheme `V` of `X` is restriction of vector bundles on
`T ×_B X` to the preimage of `V`, once this preimage is identified with `T ×_B V`. -/
noncomputable def restrictOpensObjEquivIso (V : X.left.Opens) :
    ((restrictOpens n V).app (.mk (op T))).toFunctor ⋙ (objEquiv n _ T).functor ⋙
        (FiniteLocallyFreeSheaf.FixedRank.pullback (preimageSndIso T V).hom).core ≅
      (objEquiv n X T).functor ⋙
        (FiniteLocallyFreeSheaf.FixedRank.pullback (pullback.snd T.hom X.hom ⁻¹ᵁ V).ι).core :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mappingRestrictObjEquivIso n (Scheme.overOpensι X V) T) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ((Functor.coreComp _ _).symm ≪≫
      (FiniteLocallyFreeSheaf.FixedRank.pullbackComp _ _ ≪≫
        eqToIso (congrArg _ (preimageSndIso_hom_comp_fiberProduct_map_app T V))).core)

/-- The comparison `restrictOpensObjEquivIso` is composed of the comparison for restriction along
`V ⟶ X` and the composition comparison of pullbacks of vector bundles. -/
lemma restrictOpensObjEquivIso_hom_app_iso_hom (V : X.left.Opens)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    ((restrictOpensObjEquivIso n T V).hom.app E).iso.hom =
      (FiniteLocallyFreeSheaf.FixedRank.pullback (preimageSndIso T V).hom).map
          ((mappingRestrictObjEquivIso n (Scheme.overOpensι X V) T).hom.app E).iso.hom ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackComp (preimageSndIso T V).hom
          (((Over.fiberProduct B).map (Scheme.overOpensι X V)).app T)).hom.app
            ((objEquiv n X T).functor.obj E).of ≫
        eqToHom (congrArg (fun q ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback q).obj
          ((objEquiv n X T).functor.obj E).of)
            (preimageSndIso_hom_comp_fiberProduct_map_app T V)) := by
  -- The omitted factors are components of associators and of `Functor.coreComp`, which are
  -- identities by definition.
  have h := eqToHom_app (congrArg (FiniteLocallyFreeSheaf.FixedRank.pullback (r := n))
    (preimageSndIso_hom_comp_fiberProduct_map_app T V)) ((objEquiv n X T).functor.obj E).of
  change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ _ = _
  simp only [Category.id_comp]
  exact congrArg (_ ≫ _ ≫ ·) h

/-- The inverse of `restrictOpensObjEquivIso` is composed of the inverses of the two comparisons in
`restrictOpensObjEquivIso_hom_app_iso_hom`. -/
lemma restrictOpensObjEquivIso_inv_app_iso_hom (V : X.left.Opens)
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    ((restrictOpensObjEquivIso n T V).inv.app E).iso.hom =
      eqToHom (congrArg (fun q ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback q).obj
          ((objEquiv n X T).functor.obj E).of)
            (preimageSndIso_hom_comp_fiberProduct_map_app T V).symm) ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullbackComp (preimageSndIso T V).hom
          (((Over.fiberProduct B).map (Scheme.overOpensι X V)).app T)).inv.app
            ((objEquiv n X T).functor.obj E).of ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullback (preimageSndIso T V).hom).map
          ((mappingRestrictObjEquivIso n (Scheme.overOpensι X V) T).inv.app E).iso.hom := by
  -- The omitted factors are components of associators and of `Functor.coreComp`, which are
  -- identities by definition.
  have h := eqToHom_app (congrArg (FiniteLocallyFreeSheaf.FixedRank.pullback (r := n))
    (preimageSndIso_hom_comp_fiberProduct_map_app T V).symm) ((objEquiv n X T).functor.obj E).of
  rw [← h]
  change (((_ ≫ 𝟙 _) ≫ 𝟙 _) ≫ _) ≫ 𝟙 _ = _
  simp only [Category.comp_id]
  -- By the definitions of `Functor.core` and of whiskering, the factors are those of the claim.
  exact Category.assoc _ _ _

variable {n T}

/-- For points `E` and `F` of the stack over `T`, the morphisms between their restrictions to an
open subscheme `V` of `X` are the isomorphisms between the restrictions of the corresponding vector
bundles on `T ×_B X` to the preimage of `V`. -/
noncomputable def restrictOpensHomEquiv (V : X.left.Opens)
    (E F : (vectorBundleStack n X).obj (.mk (op T))) :
    (((restrictOpens n V).app (.mk (op T))).toFunctor.obj E ⟶
        ((restrictOpens n V).app (.mk (op T))).toFunctor.obj F) ≃
      ((FiniteLocallyFreeSheaf.FixedRank.pullback (pullback.snd T.hom X.hom ⁻¹ᵁ V).ι).core.obj
          ((objEquiv n X T).functor.obj E) ⟶
        (FiniteLocallyFreeSheaf.FixedRank.pullback (pullback.snd T.hom X.hom ⁻¹ᵁ V).ι).core.obj
          ((objEquiv n X T).functor.obj F)) :=
  (Functor.FullyFaithful.ofFullyFaithful ((objEquiv n _ T).functor ⋙
      (FiniteLocallyFreeSheaf.FixedRank.pullback (preimageSndIso T V).hom).core)).homEquiv.trans
    (((restrictOpensObjEquivIso n T V).app E).homCongr ((restrictOpensObjEquivIso n T V).app F))

/-- `restrictOpensHomEquiv` is conjugation by the comparison `restrictOpensObjEquivIso`. -/
lemma restrictOpensHomEquiv_apply (V : X.left.Opens)
    {E F : (vectorBundleStack n X).obj (.mk (op T))}
    (s : ((restrictOpens n V).app (.mk (op T))).toFunctor.obj E ⟶
      ((restrictOpens n V).app (.mk (op T))).toFunctor.obj F) :
    restrictOpensHomEquiv V E F s = (restrictOpensObjEquivIso n T V).inv.app E ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullback (preimageSndIso T V).hom).core.map
        ((objEquiv n _ T).functor.map s) ≫ (restrictOpensObjEquivIso n T V).hom.app F :=
  (rfl)

/-- `restrictOpensHomEquiv` is natural in the first point. -/
lemma restrictOpensHomEquiv_naturality_left (V : X.left.Opens)
    {E E' F : (vectorBundleStack n X).obj (.mk (op T))} (a : E ⟶ E')
    (s : ((restrictOpens n V).app (.mk (op T))).toFunctor.obj E' ⟶
      ((restrictOpens n V).app (.mk (op T))).toFunctor.obj F) :
    restrictOpensHomEquiv V E F (((restrictOpens n V).app (.mk (op T))).toFunctor.map a ≫ s) =
      (FiniteLocallyFreeSheaf.FixedRank.pullback (pullback.snd T.hom X.hom ⁻¹ᵁ V).ι).core.map
        ((objEquiv n X T).functor.map a) ≫ restrictOpensHomEquiv V E' F s := by
  have h := (restrictOpensObjEquivIso n T V).inv.naturality a
  simp only [Functor.comp_map] at h
  rw [restrictOpensHomEquiv_apply, restrictOpensHomEquiv_apply, reassoc_of% h]
  simp only [Functor.map_comp, Category.assoc]

/-- `restrictOpensHomEquiv` is natural in the second point. -/
lemma restrictOpensHomEquiv_naturality_right (V : X.left.Opens)
    {E F F' : (vectorBundleStack n X).obj (.mk (op T))}
    (s : ((restrictOpens n V).app (.mk (op T))).toFunctor.obj E ⟶
      ((restrictOpens n V).app (.mk (op T))).toFunctor.obj F) (b : F ⟶ F') :
    restrictOpensHomEquiv V E F' (s ≫ ((restrictOpens n V).app (.mk (op T))).toFunctor.map b) =
      restrictOpensHomEquiv V E F s ≫
        (FiniteLocallyFreeSheaf.FixedRank.pullback (pullback.snd T.hom X.hom ⁻¹ᵁ V).ι).core.map
          ((objEquiv n X T).functor.map b) := by
  have h := (restrictOpensObjEquivIso n T V).hom.naturality b
  simp only [Functor.comp_map] at h
  rw [restrictOpensHomEquiv_apply, restrictOpensHomEquiv_apply, Category.assoc, Category.assoc, ← h]
  simp only [Functor.map_comp, Category.assoc]

end Opens

section BaseChange

variable {X : Scheme.{u}} (f : X ⟶ B) {S T : Over B} (t : T ⟶ S)

-- The body is exposed because `vectorBundleStack.frobeniusBaseChangeObjEquivIso` and
-- `heckeStack.objEquivCompBundleIso` compare its functor with composites of pullback functors.
/-- Let `f : X ⟶ B` and let `t : T ⟶ S` be a morphism over `B`. The fibre over `t` of the stack of
vector bundles of rank `n` on `S ×_B X` over `S` is the groupoid of vector bundles of rank `n` on
`T ×_B X`. This is `vectorBundleStack.objEquiv` followed by the identification of `T ×_S (S ×_B X)`
with `T ×_B X`. -/
@[expose]
noncomputable def baseChangeObjEquiv :
    (vectorBundleStack n (Over.mk (pullback.fst S.hom f))).obj (.mk (op (Over.mk t.left))) ≌
      Core (FiniteLocallyFreeSheaf.FixedRank (pullback T.hom f) n) :=
  (objEquiv n _ _).trans
    (FiniteLocallyFreeSheaf.FixedRank.pullbackEquivOfIso n (pullbackFstBaseChangeIso f t).symm).core

/-- The vector bundle on `T ×_B X` corresponding to a point is the pullback of the vector bundle on
`T ×_S (S ×_B X)` corresponding to it. -/
@[simp]
lemma baseChangeObjEquiv_functor :
    (baseChangeObjEquiv n f t).functor = (objEquiv n _ _).functor ⋙
      (FiniteLocallyFreeSheaf.FixedRank.pullback (pullbackFstBaseChangeIso f t).inv).core := (rfl)

/-- The point corresponding to a vector bundle on `T ×_B X` is the point corresponding to its
pullback to `T ×_S (S ×_B X)`. -/
@[simp]
lemma baseChangeObjEquiv_inverse :
    (baseChangeObjEquiv n f t).inverse =
      (FiniteLocallyFreeSheaf.FixedRank.pullback (pullbackFstBaseChangeIso f t).hom).core ⋙
        (objEquiv n (Over.mk (pullback.fst S.hom f)) (Over.mk t.left)).inverse := (rfl)

end BaseChange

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
