/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Aut.Torsor
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Point
public import TauCeti.CategoryTheory.Sites.Descent.Mapping.Basic
import TauCeti.CategoryTheory.Aut.Conjugation
import TauCeti.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor
import TauCeti.CategoryTheory.Sites.Descent.Pi
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

/-!
# Mapping stacks with a framing along a subobject

Let `C` be a category with pullbacks, `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` a pseudofunctor and
`i : N ⟶ X` a morphism over `B : C`. The mapping pseudofunctor
`CategoryTheory.Pseudofunctor.mapping F X` sends `T` over `B` to the fibre of `F` over `T ×_B X`.
Fix an object `G` of `F` over `N`. This file defines the pseudofunctor
`CategoryTheory.Pseudofunctor.framedMapping F i G` whose objects over `T` are the objects `E` of `F`
over `T ×_B X` with a *framing* along `N`: an isomorphism between the restriction of `E` to
`T ×_B N` and the pullback of `G` along the projection `T ×_B N ⟶ N`. For instance, if `F` is the
stack of vector bundles of rank `n` and `G` is the trivial bundle on a closed subscheme `N` of a
curve `X`, these are the vector bundles on the curve with a full level structure along `N`.

The pullbacks of `G` form a point `mappingPoint F N G` of the mapping pseudofunctor out of `N`, and
`framedMapping F i G` is the 2-fibre product of the restriction `mapping F X ⟶ mapping F N` with
this point. So it is a stack if `F` is one. Over each `T`, the group of automorphisms of the
pullback of `G` acts on the framed objects by changing the framing, compatibly with base change in
`T`. This action is simply transitive on the framings of a fixed object `E`
(`framedMapping.existsUnique_smul_iso`). Whether `E` has a framing at all, locally on `T`, depends
on `F` and `N`.

## Main declarations

* `CategoryTheory.Pseudofunctor.mappingConst F N G T`: the pullback of `G` to `T ×_B N`, as an
  object over `T` of the mapping pseudofunctor out of `N`, and
  `CategoryTheory.Pseudofunctor.mappingPoint F N G`, the point formed by these objects;
* `CategoryTheory.Pseudofunctor.framedMapping F i G`: the pseudofunctor of objects framed along `N`,
  with constructor `framedMapping.mk` and framing `framedMapping.framing`;
* `CategoryTheory.Pseudofunctor.framedMappingForget F i G`: the morphism forgetting the framing. It
  is faithful, and `framedMapping.exists_map_eq_iff` describes the morphisms in its image;
* `CategoryTheory.Pseudofunctor.framedMapping.isStack`: framed objects form a stack if `F` is one;
* `CategoryTheory.Pseudofunctor.framedMapping.existsUnique_smul_iso`: the action on framings is
  simply transitive;
* `CategoryTheory.Pseudofunctor.framedMappingRestrict`: the restriction of a framing along
  `N' ⟶ N`. It is equivariant for the restriction `mappingConstAutRestrict` of automorphisms of the
  pullback of `G` (`framedMappingRestrict_app_obj_smul`), and functorial in `N' ⟶ N` up to the
  isomorphisms `framedMappingRestrictId` and `framedMappingRestrictComp`. The framings themselves
  are compared by `framing_framedMappingRestrict_id_hom` and
  `framing_framedMappingRestrict_framedMappingRestrict_hom`.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe v' v u' u

open TauCeti TauCeti.Stack

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {B : C}

section Const

variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (N : Over B) (G : F.obj (.mk (op N.left)))

/-- The pullback of an object `G` of `F` over `N` along the projection `T ×_B N ⟶ N`, as an object
over `T` of the mapping pseudofunctor out of `N`. -/
@[expose]
noncomputable def mappingConst (T : LocallyDiscrete (Over B)ᵒᵖ) : (mapping F N).obj T :=
  (F.map (Over.fiberProductSnd N T.as.unop).op.toLoc).toFunctor.obj G

/-- The pullback of `G` to `T' ×_B N` is the pullback along `T' ⟶ T` of its pullback to `T ×_B N`,
by the composition comparison of `F`. -/
noncomputable def mappingConstIso {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    mappingConst F N G T' ≅ ((mapping F N).map g).toFunctor.obj (mappingConst F N G T) :=
  F.compIso (Over.fiberProductSnd N T.as.unop).op (((Over.fiberProduct B).obj N).map g.as.unop).op
    (Over.fiberProductSnd N T'.as.unop).op
    (congrArg Quiver.Hom.op (Over.fiberProduct_obj_map_comp_fiberProductSnd N g.as.unop)) G

/-- The comparison `mappingConstIso` is a composition comparison of `F`. -/
lemma mappingConstIso_hom {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    (mappingConstIso F N G g).hom =
      (F.mapComp' (Over.fiberProductSnd N T.as.unop).op.toLoc
        (((Over.fiberProduct B).obj N).map g.as.unop).op.toLoc
        (Over.fiberProductSnd N T'.as.unop).op.toLoc
        (Quiver.Hom.op_toLoc_comp_op_toLoc
          (Over.fiberProduct_obj_map_comp_fiberProductSnd N g.as.unop))).hom.toNatTrans.app G :=
  F.compIso_hom _ _ _ _ G

/-- The inverse of `mappingConstIso` is an inverse composition comparison of `F`. -/
lemma mappingConstIso_inv {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    (mappingConstIso F N G g).inv =
      (F.mapComp' (Over.fiberProductSnd N T.as.unop).op.toLoc
        (((Over.fiberProduct B).obj N).map g.as.unop).op.toLoc
        (Over.fiberProductSnd N T'.as.unop).op.toLoc
        (Quiver.Hom.op_toLoc_comp_op_toLoc
          (Over.fiberProduct_obj_map_comp_fiberProductSnd N g.as.unop))).inv.toNatTrans.app G :=
  F.compIso_inv _ _ _ _ G

/-- The point of the mapping pseudofunctor out of `N` given by an object `G` of `F` over `N`: over
`T` it is the pullback `mappingConst F N G T` of `G`. -/
@[expose]
noncomputable def mappingPoint : Stack.terminal ⟶ mapping F N :=
  Stack.terminal.point (mappingConst F N G) (mappingConstIso F N G)
    (fun T ↦ by
      rw [mapping_mapId]
      exact F.mapComp'_hom_app_comp_mapId'_hom_app _ _ _ G)
    (fun f g ↦ by
      rw [mapping_mapComp]
      exact (F.mapComp'_hom_app_comp_map_mapComp'_hom_app _ _ _ _ _ _
        (Quiver.Hom.op_toLoc_comp_op_toLoc
      (Over.fiberProduct_obj_map_comp_fiberProductSnd N f.as.unop)) _
        (Quiver.Hom.op_toLoc_comp_op_toLoc
      (Over.fiberProduct_obj_map_comp_fiberProductSnd N g.as.unop)) G).symm)

/-- Over `T`, the point given by `G` is the constant functor at the pullback of `G`. -/
@[simp]
lemma mappingPoint_app_toFunctor (T : LocallyDiscrete (Over B)ᵒᵖ) :
    ((mappingPoint F N G).app T).toFunctor = (Functor.const _).obj (mappingConst F N G T) :=
  Stack.terminal.point_app_toFunctor _ _ _ _ T

/-- Over `T`, the point given by `G` takes every morphism to an identity. -/
lemma mappingPoint_app_map (T : LocallyDiscrete (Over B)ᵒᵖ)
    {x y : (Stack.terminal (C := Over B)).obj T} (f : x ⟶ y) :
    ((mappingPoint F N G).app T).toFunctor.map f = 𝟙 (mappingConst F N G T) :=
  (rfl)

/-- The naturality isomorphisms of the point given by `G` are the comparisons `mappingConstIso`. -/
@[simp]
lemma mappingPoint_naturality_hom_app {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T')
    (x : (Stack.terminal (C := Over B)).obj T) :
    ((mappingPoint F N G).naturality g).hom.toNatTrans.app x = (mappingConstIso F N G g).hom :=
  Stack.terminal.point_naturality_hom_app _ _ _ _ g x

/-- The inverse naturality isomorphisms of the point given by `G` are the inverses of
`mappingConstIso`. -/
@[simp]
lemma mappingPoint_naturality_inv_app {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T')
    (x : (Stack.terminal (C := Over B)).obj T) :
    ((mappingPoint F N G).naturality g).inv.toNatTrans.app x = (mappingConstIso F N G g).inv :=
  Stack.terminal.point_naturality_inv_app _ _ _ _ g x

/-- Pullback along `T' ⟶ T` of automorphisms of the pullback of `G` to `T ×_B N`. -/
noncomputable def mappingConstAutMap {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    Aut (mappingConst F N G T) →* Aut (mappingConst F N G T') :=
  (Aut.autMulEquivOfIso (mappingConstIso F N G g).symm).toMonoidHom.comp
    (((mapping F N).map g).toFunctor.mapAut _)

/-- The pullback of an automorphism, conjugated by the comparison `mappingConstIso`. -/
@[simp]
lemma mappingConstAutMap_apply_asIso {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T')
    (a : Aut (mappingConst F N G T)) :
    (mappingConstAutMap F N G g a).asIso = mappingConstIso F N G g ≪≫
      ((mapping F N).map g).toFunctor.mapIso a.asIso ≪≫ (mappingConstIso F N G g).symm :=
  (rfl)

/-- Pullback of automorphisms, read through identifications `m` and `m'` of the pullbacks of `G`
with objects `W` and `W'`: if `k` identifies the pullback of `W` with `W'`, compatibly with `m` and
`m'`, and the pullback of an automorphism `a` of `W` corresponds to the automorphism `a'` of `W'`
under `k`, then the pullback of the conjugate of `a` is the conjugate of `a'`. -/
lemma mappingConstAutMap_autMulEquivOfIso {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T')
    {W : (mapping F N).obj T} {W' : (mapping F N).obj T'} (m : mappingConst F N G T ≅ W)
    (m' : mappingConst F N G T' ≅ W') (k : ((mapping F N).map g).toFunctor.obj W ≅ W')
    (h : (mappingConstIso F N G g).hom ≫ ((mapping F N).map g).toFunctor.map m.hom ≫ k.hom =
      m'.hom) (a : Aut W) (a' : Aut W')
    (ha : ((mapping F N).map g).toFunctor.map a.asIso.hom ≫ k.hom = k.hom ≫ a'.asIso.hom) :
    mappingConstAutMap F N G g (Aut.autMulEquivOfIso m.symm a) =
      Aut.autMulEquivOfIso m'.symm a' := by
  obtain rfl : m' = mappingConstIso F N G g ≪≫ ((mapping F N).map g).toFunctor.mapIso m ≪≫ k :=
    Iso.ext h.symm
  refine Aut.ext (Iso.ext ?_)
  simp [← reassoc_of% ha]

section Restrict

variable {N} {N' : Over B} (j : N' ⟶ N) {G} {G' : F.obj (.mk (op N'.left))}
  (e : (F.map j.left.op.toLoc).toFunctor.obj G ≅ G')

/-- The restriction along `j : N' ⟶ N` of the pullback of `G` to `T ×_B N` is the pullback of `G'`
to `T ×_B N'`, for an identification `e` of the pullback of `G` along `j` with `G'`. -/
noncomputable def mappingConstRestrictIso (T : LocallyDiscrete (Over B)ᵒᵖ) :
    ((mappingRestrict F j).app T).toFunctor.obj (mappingConst F N G T) ≅ mappingConst F N' G' T :=
  (Cat.Hom.toNatIso (F.isoMapOfCommSq (Over.commSq_toLoc_op_fiberProductSnd j T.as.unop))).app G ≪≫
    (F.map (Over.fiberProductSnd N' T.as.unop).op.toLoc).toFunctor.mapIso e

/-- The identification `mappingConstRestrictIso` is the comparison of `F` for the commutative square
formed by the projections to `N` and `N'`, followed by the pullback of `e`. -/
lemma mappingConstRestrictIso_hom (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingConstRestrictIso F j e T).hom =
      (F.isoMapOfCommSq (Over.commSq_toLoc_op_fiberProductSnd j T.as.unop)).hom.toNatTrans.app G ≫
        (F.map (Over.fiberProductSnd N' T.as.unop).op.toLoc).toFunctor.map e.hom :=
  (rfl)

/-- The inverse of `mappingConstRestrictIso` is the pullback of the inverse of `e`, followed by the
inverse comparison of `F` for the commutative square formed by the projections to `N` and `N'`. -/
lemma mappingConstRestrictIso_inv (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingConstRestrictIso F j e T).inv =
      (F.map (Over.fiberProductSnd N' T.as.unop).op.toLoc).toFunctor.map e.inv ≫
        (F.isoMapOfCommSq
          (Over.commSq_toLoc_op_fiberProductSnd j T.as.unop)).inv.toNatTrans.app G :=
  (rfl)

/-- The identifications `mappingConstRestrictIso` are compatible with base change in `T`. -/
lemma mappingConstRestrictIso_naturality {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    (mappingConstRestrictIso F j e T').hom ≫ (mappingConstIso F N' G' g).hom =
      (((mappingRestrict F j).app T').toFunctor.map (mappingConstIso F N G g).hom ≫
        ((mappingRestrict F j).naturality g).hom.toNatTrans.app (mappingConst F N G T)) ≫
          ((mapping F N').map g).toFunctor.map (mappingConstRestrictIso F j e T).hom := by
  have h := F.isoMapOfCommSq_hom_whiskerLeft_mapComp'_app
    (Over.commSq_toLoc_op_fiberProductSnd j T.as.unop)
    (CommSq.mk ((NatTrans.op ((Over.fiberProduct B).map j)).naturality g.as)).toLoc
    (Over.commSq_toLoc_op_fiberProductSnd j T'.as.unop)
    (Quiver.Hom.op_toLoc_comp_op_toLoc
      (Over.fiberProduct_obj_map_comp_fiberProductSnd N g.as.unop))
    (Quiver.Hom.op_toLoc_comp_op_toLoc
      (Over.fiberProduct_obj_map_comp_fiberProductSnd N' g.as.unop)) G
  have h' := (F.mapComp' _ _ _ (Quiver.Hom.op_toLoc_comp_op_toLoc
    (Over.fiberProduct_obj_map_comp_fiberProductSnd N' g.as.unop))).hom.toNatTrans.naturality e.hom
  have key := h =≫ (F.map _).toFunctor.map ((F.map _).toFunctor.map e.hom)
  simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map] at h' key
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp] at key
  rw [mappingConstRestrictIso_hom, mappingConstRestrictIso_hom, mappingConstIso_hom,
    mappingConstIso_hom, mappingRestrict_naturality, Category.assoc]
  -- The fibres and pullback functors of `mapping F N'` are those of `F` only by definition, so
  -- `rw` does not find the remaining composites of the goal.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans key)

/-- For the identity of `N` and the unit comparison of `F`, the identification
`mappingConstRestrictIso` is the unit comparison `mappingRestrictId` of restriction. -/
lemma mappingConstRestrictIso_id_hom (e : (F.map (𝟙 N : N ⟶ N).left.op.toLoc).toFunctor.obj G ≅ G)
    (he : e.hom = (F.mapId' (𝟙 N : N ⟶ N).left.op.toLoc rfl).hom.toNatTrans.app G)
    (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingConstRestrictIso F (𝟙 N) e T).hom =
      ((mappingRestrictId F N).hom.as.app T).toNatTrans.app (mappingConst F N G T) := by
  rw [mappingConstRestrictIso_hom, he, mappingRestrictId_hom_as_app]
  exact F.isoMapOfCommSq_hom_whiskerRight_mapId'_app _ _ _ G

/-- For a composite `j' ≫ j = l` and identifications `e`, `e'` and `e''` which are compatible with
the composition comparison of `F`, the identification `mappingConstRestrictIso` along `l` is the
one along `j`, followed by the one along `j'`. -/
lemma mappingConstRestrictIso_comp_hom {N'' : Over B} {G'' : F.obj (.mk (op N''.left))}
    (j' : N'' ⟶ N') (l : N'' ⟶ N) (hl : j' ≫ j = l)
    (e' : (F.map j'.left.op.toLoc).toFunctor.obj G' ≅ G'')
    (e'' : (F.map l.left.op.toLoc).toFunctor.obj G ≅ G'')
    (he : e''.hom = (F.mapComp' j.left.op.toLoc j'.left.op.toLoc l.left.op.toLoc
      (by rw [← hl]; rfl)).hom.toNatTrans.app G ≫
        (F.map j'.left.op.toLoc).toFunctor.map e.hom ≫ e'.hom)
    (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingConstRestrictIso F l e'' T).hom =
      ((mappingRestrictComp F j' j l hl).hom.as.app T).toNatTrans.app (mappingConst F N G T) ≫
        ((mappingRestrict F j').app T).toFunctor.map (mappingConstRestrictIso F j e T).hom ≫
          (mappingConstRestrictIso F j' e' T).hom := by
  have h := F.isoMapOfCommSq_hom_whiskerRight_mapComp'_app
    (Over.commSq_toLoc_op_fiberProductSnd j T.as.unop)
    (Over.commSq_toLoc_op_fiberProductSnd j' T.as.unop)
    (Over.commSq_toLoc_op_fiberProductSnd l T.as.unop) (by rw [← hl]; rfl)
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← NatTrans.comp_app, ← Functor.map_comp, hl]) G
  have h' := (F.isoMapOfCommSq
    (Over.commSq_toLoc_op_fiberProductSnd j' T.as.unop)).hom.toNatTrans.naturality e.hom
  simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map] at h h'
  have key := h =≫ (F.map _).toFunctor.map ((F.map j'.left.op.toLoc).toFunctor.map e.hom ≫ e'.hom)
  simp only [Category.assoc, CategoryTheory.Functor.map_comp, ← reassoc_of% h'] at key
  rw [mappingConstRestrictIso_hom, mappingConstRestrictIso_hom, mappingConstRestrictIso_hom, he,
    mappingRestrictComp_hom_as_app]
  -- The fibres and pullback functors of the mapping pseudofunctors are those of `F` only by
  -- definition, so `rw` does not find the remaining composites of the goal.
  refine (congrArg (_ ≫ ·) ?_).trans (key.trans (congrArg (_ ≫ ·) ?_))
  · exact ((F.map _).toFunctor.map_comp _ _).trans
      (congrArg (_ ≫ ·) ((F.map _).toFunctor.map_comp _ _))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((F.map (((Over.fiberProduct B).map j').app T.as.unop).op.toLoc).toFunctor.map_comp _ _).symm)

/-- The restriction along `j : N' ⟶ N` of the point given by `G` is the point given by `G'`, for an
identification `e` of the pullback of `G` along `j` with `G'`. -/
noncomputable def mappingPointRestrictIso :
    mappingPoint F N G ≫ mappingRestrict F j ≅ mappingPoint F N' G' :=
  -- Both points are constant functors, by definition of `terminal.point`.
  Stack.terminal.pointIso (fun T _ ↦ mappingConstRestrictIso F j e T) fun g _ ↦ by
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    exact mappingConstRestrictIso_naturality F j e g

/-- The components of `mappingPointRestrictIso` are the identifications
`mappingConstRestrictIso`. -/
@[simp]
lemma mappingPointRestrictIso_hom_as_app_toNatTrans_app (T : LocallyDiscrete (Over B)ᵒᵖ)
    (x : (Stack.terminal (C := Over B)).obj T) :
    ((mappingPointRestrictIso F j e).hom.as.app T).toNatTrans.app x =
      (mappingConstRestrictIso F j e T).hom :=
  (rfl)

/-- The components of the inverse of `mappingPointRestrictIso` are the inverses of
`mappingConstRestrictIso`. -/
@[simp]
lemma mappingPointRestrictIso_inv_as_app_toNatTrans_app (T : LocallyDiscrete (Over B)ᵒᵖ)
    (x : (Stack.terminal (C := Over B)).obj T) :
    ((mappingPointRestrictIso F j e).inv.as.app T).toNatTrans.app x =
      (mappingConstRestrictIso F j e T).inv :=
  (rfl)

/-- Restriction along `j : N' ⟶ N` of automorphisms of the pullback of `G` to `T ×_B N`, for an
identification `e` of the pullback of `G` along `j` with `G'`. -/
noncomputable def mappingConstAutRestrict (T : LocallyDiscrete (Over B)ᵒᵖ) :
    Aut (mappingConst F N G T) →* Aut (mappingConst F N' G' T) :=
  (Aut.autMulEquivOfIso (mappingConstRestrictIso F j e T)).toMonoidHom.comp
    (((mappingRestrict F j).app T).toFunctor.mapAut _)

/-- The restriction of an automorphism, conjugated by the identification
`mappingConstRestrictIso`. -/
@[simp]
lemma mappingConstAutRestrict_apply_asIso (T : LocallyDiscrete (Over B)ᵒᵖ)
    (a : Aut (mappingConst F N G T)) :
    (mappingConstAutRestrict F j e T a).asIso = (mappingConstRestrictIso F j e T).symm ≪≫
      ((mappingRestrict F j).app T).toFunctor.mapIso a.asIso ≪≫ mappingConstRestrictIso F j e T :=
  (rfl)

/-- Restriction of automorphisms, read through identifications `m` and `m'` of the pullbacks of `G`
and `G'` with objects `W` and `W'`: if `k` identifies the restriction of `W` with `W'`, compatibly
with `m` and `m'`, and the restriction of an automorphism `a` of `W` corresponds to the automorphism
`a'` of `W'` under `k`, then the restriction of the conjugate of `a` is the conjugate of `a'`. -/
lemma mappingConstAutRestrict_autMulEquivOfIso (T : LocallyDiscrete (Over B)ᵒᵖ)
    {W : (mapping F N).obj T} {W' : (mapping F N').obj T} (m : mappingConst F N G T ≅ W)
    (m' : mappingConst F N' G' T ≅ W') (k : ((mappingRestrict F j).app T).toFunctor.obj W ≅ W')
    (h : (mappingConstRestrictIso F j e T).hom ≫ m'.hom =
      ((mappingRestrict F j).app T).toFunctor.map m.hom ≫ k.hom) (a : Aut W) (a' : Aut W')
    (ha : ((mappingRestrict F j).app T).toFunctor.map a.asIso.hom ≫ k.hom =
      k.hom ≫ a'.asIso.hom) :
    mappingConstAutRestrict F j e T (Aut.autMulEquivOfIso m.symm a) =
      Aut.autMulEquivOfIso m'.symm a' :=
  (Aut.autMulEquivOfIso_eq_iff _ _ _).2 (by rw [← cancel_mono m'.hom]; simp [h, reassoc_of% h, ha])

end Restrict

end Const

section Framed

variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max u' v'}) {N X : Over B} (i : N ⟶ X)
  (G : F.obj (.mk (op N.left)))

/-- The pseudofunctor of objects of `F` over `T ×_B X` with a framing along `i : N ⟶ X`: an
isomorphism between their restriction to `T ×_B N` and the pullback of `G`. It is the 2-fibre
product of the restriction from `X` to `N` with the point given by `G`. -/
@[expose]
noncomputable def framedMapping : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{v', max u' v'} :=
  twoFiberProduct.{u', v'} (mappingRestrict F i) (mappingPoint F N G)

/-- Forget the framing. -/
@[expose]
noncomputable def framedMappingForget : framedMapping F i G ⟶ mapping F X :=
  twoFiberProduct.fst.{u', v'} (mappingRestrict F i) (mappingPoint F N G)

namespace framedMapping

/-- Framed objects of a pseudofunctor in groupoids form a pseudofunctor in groupoids. -/
instance isGroupoid_obj [∀ U, IsGroupoid (F.obj U)] (T : LocallyDiscrete (Over B)ᵒᵖ) :
    IsGroupoid ((framedMapping F i G).obj T) :=
  inferInstanceAs
    (IsGroupoid ((twoFiberProduct.{u', v'} (mappingRestrict F i) (mappingPoint F N G)).obj T))

variable (J : GrothendieckTopology C)

/-- **Framed objects of a stack form a stack.** -/
instance isStack [F.IsStack J] : (framedMapping F i G).IsStack (J.over B) :=
  inferInstanceAs
    ((twoFiberProduct.{u', v'} (mappingRestrict F i) (mappingPoint F N G)).IsStack (J.over B))

variable {F i G} {T T' : LocallyDiscrete (Over B)ᵒᵖ}

/-- The framing of a framed object. -/
noncomputable def framing (x : (framedMapping F i G).obj T) :
    ((mappingRestrict F i).app T).toFunctor.obj
        (((framedMappingForget F i G).app T).toFunctor.obj x) ≅ mappingConst F N G T :=
  x.iso

/-- The framed object given by an object `E` and a framing `φ` of `E`. -/
@[expose]
noncomputable def mk (E : (mapping F X).obj T)
    (φ : ((mappingRestrict F i).app T).toFunctor.obj E ≅ mappingConst F N G T) :
    (framedMapping F i G).obj T :=
  twoFiberProduct.overPoint.mk.{u', v'} E φ

/-- The object underlying `mk E φ` is `E`. -/
@[simp]
lemma framedMappingForget_app_obj_mk (E : (mapping F X).obj T)
    (φ : ((mappingRestrict F i).app T).toFunctor.obj E ≅ mappingConst F N G T) :
    ((framedMappingForget F i G).app T).toFunctor.obj (mk E φ) = E :=
  (rfl)

/-- The framing of `mk E φ` is `φ`. -/
@[simp]
lemma framing_mk (E : (mapping F X).obj T)
    (φ : ((mappingRestrict F i).app T).toFunctor.obj E ≅ mappingConst F N G T) :
    framing (mk E φ) = φ :=
  (rfl)

/-- The framing is the isomorphism with the point of an object of the 2-fibre product. -/
lemma framing_eq_structureIso (x : (framedMapping F i G).obj T) :
    framing x = twoFiberProduct.overPoint.structureIso.{u', v'} x :=
  -- The point is a constant functor, so the isomorphisms differ by an identity.
  Iso.ext <| (Category.comp_id _).symm.trans <|
    (congrArg ((framing x).hom ≫ ·) (mappingPoint_app_map F N G T
      (eqToHom (Unique.eq_default x.snd))).symm).trans
        (twoFiberProduct.overPoint.structureIso_hom.{u', v'} x).symm

/-- A framed object is given by its underlying object and its framing. -/
@[simp]
lemma mk_framing (x : (framedMapping F i G).obj T) :
    mk (((framedMappingForget F i G).app T).toFunctor.obj x) (framing x) = x :=
  -- `mk` is by definition that of `overPoint`, and the first projection sends an object to its
  -- component `fst`.
  (congrArg (mk _) (framing_eq_structureIso x)).trans
    (twoFiberProduct.overPoint.mk_structureIso.{u', v'} x)

variable (F i G T) in
/-- A morphism of framed objects is determined by the underlying morphism. -/
instance faithful_framedMappingForget_app :
    ((framedMappingForget F i G).app T).toFunctor.Faithful :=
  twoFiberProduct.faithful_fst_app (mappingRestrict F i) (mappingPoint F N G) T

/-- A morphism between the underlying objects is a morphism of framed objects if and only if it
is compatible with the framings. -/
lemma exists_map_eq_iff {x y : (framedMapping F i G).obj T}
    (a : ((framedMappingForget F i G).app T).toFunctor.obj x ⟶
      ((framedMappingForget F i G).app T).toFunctor.obj y) :
    (∃ f : x ⟶ y, ((framedMappingForget F i G).app T).toFunctor.map f = a) ↔
      ((mappingRestrict F i).app T).toFunctor.map a ≫ (framing y).hom = (framing x).hom := by
  rw [framing_eq_structureIso, framing_eq_structureIso]
  -- The first projection sends a morphism to its component `fst` by definition.
  exact twoFiberProduct.overPoint.exists_fst_eq_iff.{u', v'} a

/-- The object underlying the pullback of a framed object is the pullback of the underlying
object. -/
@[simp]
lemma framedMappingForget_app_obj_map_obj (g : T ⟶ T') (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).app T').toFunctor.obj
        (((framedMapping F i G).map g).toFunctor.obj x) =
      ((mapping F X).map g).toFunctor.obj
        (((framedMappingForget F i G).app T).toFunctor.obj x) :=
  (rfl)

/-- The morphism underlying the pullback of a morphism of framed objects is the pullback of the
underlying morphism. -/
@[simp]
lemma framedMappingForget_app_map_map_map (g : T ⟶ T') {x y : (framedMapping F i G).obj T}
    (f : x ⟶ y) :
    ((framedMappingForget F i G).app T').toFunctor.map
        (((framedMapping F i G).map g).toFunctor.map f) =
      ((mapping F X).map g).toFunctor.map
        (((framedMappingForget F i G).app T).toFunctor.map f) :=
  (rfl)

/-- Forgetting the framing commutes with pullback on the nose: the naturality isomorphisms are
identities. -/
@[simp]
lemma framedMappingForget_naturality_hom_toNatTrans_app (g : T ⟶ T')
    (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).naturality g).hom.toNatTrans.app x =
      𝟙 (((mapping F X).map g).toFunctor.obj
        (((framedMappingForget F i G).app T).toFunctor.obj x)) :=
  (rfl)

/-- The inverse naturality isomorphisms of `framedMappingForget` are identities. -/
@[simp]
lemma framedMappingForget_naturality_inv_toNatTrans_app (g : T ⟶ T')
    (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).naturality g).inv.toNatTrans.app x =
      𝟙 (((mapping F X).map g).toFunctor.obj
        (((framedMappingForget F i G).app T).toFunctor.obj x)) :=
  (rfl)

/-- The morphisms underlying the unit comparisons of framed objects are those of `mapping F X`. -/
@[simp]
lemma framedMappingForget_app_map_mapId'_hom (f : T ⟶ T) (hf : f = 𝟙 T)
    (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).app T).toFunctor.map
        (((framedMapping F i G).mapId' f hf).hom.toNatTrans.app x) =
      ((mapping F X).mapId' f hf).hom.toNatTrans.app
        (((framedMappingForget F i G).app T).toFunctor.obj x) :=
  twoFiberProduct.mapId'_hom_app_fst (mappingRestrict F i) (mappingPoint F N G) f hf x

/-- The morphisms underlying the inverse unit comparisons of framed objects are those of
`mapping F X`. -/
@[simp]
lemma framedMappingForget_app_map_mapId'_inv (f : T ⟶ T) (hf : f = 𝟙 T)
    (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).app T).toFunctor.map
        (((framedMapping F i G).mapId' f hf).inv.toNatTrans.app x) =
      ((mapping F X).mapId' f hf).inv.toNatTrans.app
        (((framedMappingForget F i G).app T).toFunctor.obj x) :=
  twoFiberProduct.mapId'_inv_app_fst (mappingRestrict F i) (mappingPoint F N G) f hf x

/-- The morphisms underlying the composition comparisons of framed objects are those of
`mapping F X`. -/
@[simp]
lemma framedMappingForget_app_map_mapComp'_hom {T'' : LocallyDiscrete (Over B)ᵒᵖ} (f : T ⟶ T')
    (g : T' ⟶ T'') (fg : T ⟶ T'') (h : f ≫ g = fg) (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).app T'').toFunctor.map
        (((framedMapping F i G).mapComp' f g fg h).hom.toNatTrans.app x) =
      ((mapping F X).mapComp' f g fg h).hom.toNatTrans.app
        (((framedMappingForget F i G).app T).toFunctor.obj x) :=
  twoFiberProduct.mapComp'_hom_app_fst (mappingRestrict F i) (mappingPoint F N G) f g fg h x

/-- The morphisms underlying the inverse composition comparisons of framed objects are those of
`mapping F X`. -/
@[simp]
lemma framedMappingForget_app_map_mapComp'_inv {T'' : LocallyDiscrete (Over B)ᵒᵖ} (f : T ⟶ T')
    (g : T' ⟶ T'') (fg : T ⟶ T'') (h : f ≫ g = fg) (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).app T'').toFunctor.map
        (((framedMapping F i G).mapComp' f g fg h).inv.toNatTrans.app x) =
      ((mapping F X).mapComp' f g fg h).inv.toNatTrans.app
        (((framedMappingForget F i G).app T).toFunctor.obj x) :=
  twoFiberProduct.mapComp'_inv_app_fst (mappingRestrict F i) (mappingPoint F N G) f g fg h x

/-- The framing of the pullback of a framed object along `T' ⟶ T` is the pullback of its framing, up
to the comparisons of the restriction to `N` and of the pullbacks of `G`. -/
@[simp]
lemma framing_map_obj_hom (g : T ⟶ T') (x : (framedMapping F i G).obj T) :
    (framing (((framedMapping F i G).map g).toFunctor.obj x)).hom =
      ((mappingRestrict F i).naturality g).hom.toNatTrans.app _ ≫
        ((mapping F N).map g).toFunctor.map (framing x).hom ≫ (mappingConstIso F N G g).inv :=
  (rfl)

/-- `framing_map_obj_hom`, for framings read through identifications `a` and `c` of the pullbacks
of `G` to `T ×_B N` and `T' ×_B N` with other objects. If `b` compares `a` with `c`, then the
framing of the pullback, followed by `c`, is the pullback of the framing followed by `a`, followed
by `b`. -/
lemma framing_map_obj_hom_comp (g : T ⟶ T') (x : (framedMapping F i G).obj T)
    {W : (mapping F N).obj T} {W' : (mapping F N).obj T'} (a : mappingConst F N G T ⟶ W)
    (b : ((mapping F N).map g).toFunctor.obj W ⟶ W') (c : mappingConst F N G T' ⟶ W')
    (h : (mappingConstIso F N G g).hom ≫ ((mapping F N).map g).toFunctor.map a ≫ b = c) :
    (framing (((framedMapping F i G).map g).toFunctor.obj x)).hom ≫ c =
      ((mappingRestrict F i).naturality g).hom.toNatTrans.app _ ≫
        ((mapping F N).map g).toFunctor.map ((framing x).hom ≫ a) ≫ b := by
  let M := ((mapping F N).map g).toFunctor
  let e := mappingConstIso F N G g
  -- `simp` proves the computation for an abstract `ν`. In the goal, `ν` ends in the restriction of
  -- the pullback of the object underlying `x`, which is `M.obj _` only by definition.
  have h' {Z} (ν : Z ⟶ M.obj _) : (ν ≫ M.map (framing x).hom ≫ e.inv) ≫ e.hom ≫ M.map a ≫ b =
      ν ≫ M.map ((framing x).hom ≫ a) ≫ b := by simp
  rw [← h, framing_map_obj_hom]
  exact h' _

/-- The automorphisms of the pullback of `G` to `T ×_B N` act on framed objects over `T` through
their action on the framing by composition. -/
noncomputable instance : MulAction (Aut (mappingConst F N G T)) ((framedMapping F i G).obj T) where
  smul g x := mk _ (g • framing x)
  one_smul x := (congrArg (mk _) (one_smul _ (framing x))).trans (mk_framing x)
  mul_smul g g' x := congrArg (mk _) ((mul_smul g g' (framing x)).trans
    (congrArg (g • ·) (framing_mk _ (g' • framing x)).symm))

/-- The action changes the framing and keeps the underlying object. -/
lemma smul_def (g : Aut (mappingConst F N G T)) (x : (framedMapping F i G).obj T) :
    g • x = mk (((framedMappingForget F i G).app T).toFunctor.obj x) (g • framing x) :=
  (rfl)

/-- The action does not change the underlying object. -/
@[simp]
lemma framedMappingForget_app_obj_smul (g : Aut (mappingConst F N G T))
    (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).app T).toFunctor.obj (g • x) =
      ((framedMappingForget F i G).app T).toFunctor.obj x :=
  (rfl)

/-- The framing of `g • x` is the framing of `x`, acted on by `g`: the composite of the framing with
the automorphism `g`. -/
@[simp]
lemma framing_smul (g : Aut (mappingConst F N G T)) (x : (framedMapping F i G).obj T) :
    framing (g • x) = g • framing x :=
  (rfl)

/-- The action, read through an identification `m` of the pullback of `G` with an object `W`: the
conjugate of an automorphism `a` of `W` composes the framing followed by `m` with `a`. -/
lemma framing_autMulEquivOfIso_smul_hom_comp {W : (mapping F N).obj T}
    (m : mappingConst F N G T ≅ W) (a : Aut W) (x : (framedMapping F i G).obj T) :
    (framing (Aut.autMulEquivOfIso m.symm a • x)).hom ≫ m.hom =
      ((framing x).hom ≫ m.hom) ≫ a.asIso.hom := by
  -- The object underlying a translate of `x` is the one underlying `x` only by definition, so `rw`
  -- with `framing_smul` in the goal gives a term which `simp` does not rewrite.
  have h : (Aut.autMulEquivOfIso m.symm a • framing x).hom ≫ m.hom =
      ((framing x).hom ≫ m.hom) ≫ a.asIso.hom := by simp
  rw [← h]
  exact congrArg (fun φ : (((mappingRestrict F i).app T).toFunctor.obj
    (((framedMappingForget F i G).app T).toFunctor.obj x) ≅ mappingConst F N G T) ↦
      φ.hom ≫ m.hom) (framing_smul _ x)

/-- The action on framed objects is compatible with pullback along `T' ⟶ T`. -/
@[simp]
lemma map_obj_smul (g : T ⟶ T') (a : Aut (mappingConst F N G T)) (x : (framedMapping F i G).obj T) :
    ((framedMapping F i G).map g).toFunctor.obj (a • x) =
      mappingConstAutMap F N G g a • ((framedMapping F i G).map g).toFunctor.obj x := by
  -- By definition (`smul_def`), the right side is `mk` of a translated framing. The objects
  -- underlying both sides are the pullback of the object underlying `x`, which `rw` does not see.
  refine (mk_framing _).symm.trans (congrArg (mk _) ?_)
  let M := ((mapping F N).map g).toFunctor
  let c := (mappingConstIso F N G g).symm
  exact Iso.eq_smul_of_hom_eq_map M (φ := framing x) (c := c) (framing_map_obj_hom g x)
    ((framing_map_obj_hom g (a • x)).trans
      (congrArg (fun φ ↦ _ ≫ M.map (Iso.hom φ) ≫ c.hom) (framing_smul a x)))
    (mappingConstAutMap_apply_asIso F N G g a)

/-- An isomorphism of framed objects, from an isomorphism of the underlying objects which is
compatible with the framings. -/
noncomputable def isoMk {x y : (framedMapping F i G).obj T}
    (a : ((framedMappingForget F i G).app T).toFunctor.obj x ≅
      ((framedMappingForget F i G).app T).toFunctor.obj y)
    (h : ((mappingRestrict F i).app T).toFunctor.map a.hom ≫ (framing y).hom = (framing x).hom) :
    x ≅ y :=
  twoFiberProduct.overPoint.isoMk.{u', v'} a (by
    rw [framing_eq_structureIso, framing_eq_structureIso] at h
    -- The first projection sends an object to its component `fst` by definition.
    exact h)

/-- The isomorphism underlying `isoMk a h` is `a`. -/
@[simp]
lemma framedMappingForget_app_mapIso_isoMk {x y : (framedMapping F i G).obj T}
    (a : ((framedMappingForget F i G).app T).toFunctor.obj x ≅
      ((framedMappingForget F i G).app T).toFunctor.obj y)
    (h : ((mappingRestrict F i).app T).toFunctor.map a.hom ≫ (framing y).hom = (framing x).hom) :
    ((framedMappingForget F i G).app T).toFunctor.mapIso (isoMk a h) = a :=
  -- As in `mk_framing`, `isoMk` and the first projection are evaluated by definition.
  Iso.ext (twoFiberProduct.overPoint.isoMk_hom_fst.{u', v'} a _)

/-- The morphism underlying `isoMk a h` is `a`. -/
@[simp]
lemma framedMappingForget_app_map_isoMk_hom {x y : (framedMapping F i G).obj T}
    (a : ((framedMappingForget F i G).app T).toFunctor.obj x ≅
      ((framedMappingForget F i G).app T).toFunctor.obj y)
    (h : ((mappingRestrict F i).app T).toFunctor.map a.hom ≫ (framing y).hom = (framing x).hom) :
    ((framedMappingForget F i G).app T).toFunctor.map (isoMk a h).hom = a.hom :=
  congrArg Iso.hom (framedMappingForget_app_mapIso_isoMk a h)

/-- The morphism underlying the inverse of `isoMk a h` is the inverse of `a`. -/
@[simp]
lemma framedMappingForget_app_map_isoMk_inv {x y : (framedMapping F i G).obj T}
    (a : ((framedMappingForget F i G).app T).toFunctor.obj x ≅
      ((framedMappingForget F i G).app T).toFunctor.obj y)
    (h : ((mappingRestrict F i).app T).toFunctor.map a.hom ≫ (framing y).hom = (framing x).hom) :
    ((framedMappingForget F i G).app T).toFunctor.map (isoMk a h).inv = a.inv :=
  congrArg Iso.inv (framedMappingForget_app_mapIso_isoMk a h)

/-- **The action on framings is simply transitive.** For framed objects `x` and `y` over `T` and an
isomorphism `a` between their underlying objects, there is exactly one automorphism `g` of the
pullback of `G` to `T ×_B N` such that `a` is an isomorphism of framed objects from `g • x` to
`y`. -/
theorem existsUnique_smul_iso (x y : (framedMapping F i G).obj T)
    (a : ((framedMappingForget F i G).app T).toFunctor.obj x ≅
      ((framedMappingForget F i G).app T).toFunctor.obj y) :
    ∃! g : Aut (mappingConst F N G T), ∃ e : g • x ≅ y,
      ((framedMappingForget F i G).app T).toFunctor.mapIso e = a := by
  -- `a` is an isomorphism `g • x ≅ y` if and only if `g` carries the framing of `x` to the framing
  -- of `y` read through `a`, and `Aut` acts simply transitively on isomorphisms.
  refine (existsUnique_congr fun g ↦ ?_).2 (Iso.existsUnique_smul_eq (framing x)
    (((mappingRestrict F i).app T).toFunctor.mapIso a ≪≫ framing y))
  -- The object underlying `g • x` is the one underlying `x` only by definition. So `a` is also a
  -- morphism from the object underlying `g • x`, and `(x := g • x)` says so where it is used.
  have hg : (framing (g • x)).hom = (g • framing x).hom := congrArg Iso.hom (framing_smul g x)
  have ha : (((mappingRestrict F i).app T).toFunctor.mapIso a ≪≫ framing y).hom =
      ((mappingRestrict F i).app T).toFunctor.map a.hom ≫ (framing y).hom := by
    rw [Iso.trans_hom, Functor.mapIso_hom]
  refine ⟨fun ⟨e, he⟩ ↦ Iso.ext ?_, fun h ↦ ?_⟩
  · exact hg.symm.trans
      (((exists_map_eq_iff (x := g • x) a.hom).1 ⟨e.hom, congrArg Iso.hom he⟩).symm.trans ha.symm)
  · exact ⟨isoMk (x := g • x) a (ha.symm.trans ((congrArg Iso.hom h).symm.trans hg.symm)),
      framedMappingForget_app_mapIso_isoMk (x := g • x) a _⟩

/-- An isomorphism of morphisms `φ` and `ψ` from a pseudofunctor `K` to the pseudofunctor of framed
objects, from an isomorphism of the composites with `framedMappingForget` which is compatible with
the framings. -/
noncomputable def strongTransIsoMk {K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{v', max u' v'}}
    {φ ψ : K ⟶ framedMapping F i G}
    (e : φ ≫ framedMappingForget F i G ≅ ψ ≫ framedMappingForget F i G)
    (h : ∀ T (x : K.obj T), ((mappingRestrict F i).app T).toFunctor.map
        ((e.hom.as.app T).toNatTrans.app x) ≫ (framing ((ψ.app T).toFunctor.obj x)).hom =
      (framing ((φ.app T).toFunctor.obj x)).hom) : φ ≅ ψ :=
  twoFiberProduct.isoMk.{u', v'} (mappingRestrict F i) (mappingPoint F N G) e
    ⟨terminal.homMk _ _, terminal.homMk _ _, Stack.terminal.hom_ext _ _ _ _,
      Stack.terminal.hom_ext _ _ _ _⟩ (by
      ext T x
      -- The structure isomorphisms of the 2-fibre product are the framings, and the associators of
      -- `Cat` and the morphisms of the terminal pseudofunctor give identities, by definition.
      change ((mappingRestrict F i).app T).toFunctor.map ((e.hom.as.app T).toNatTrans.app x) ≫
          𝟙 _ ≫ (framing ((ψ.app T).toFunctor.obj x)).hom ≫ 𝟙 _ =
        𝟙 _ ≫ (framing ((φ.app T).toFunctor.obj x)).hom ≫ 𝟙 _ ≫ 𝟙 _
      simpa using h T x)

/-- The morphisms of `F` underlying `strongTransIsoMk e h` are the components of `e`. -/
@[simp]
lemma framedMappingForget_app_map_strongTransIsoMk_hom
    {K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{v', max u' v'}} {φ ψ : K ⟶ framedMapping F i G}
    (e : φ ≫ framedMappingForget F i G ≅ ψ ≫ framedMappingForget F i G)
    (h : ∀ T (x : K.obj T), ((mappingRestrict F i).app T).toFunctor.map
        ((e.hom.as.app T).toNatTrans.app x) ≫ (framing ((ψ.app T).toFunctor.obj x)).hom =
      (framing ((φ.app T).toFunctor.obj x)).hom) (x : K.obj T) :
    ((framedMappingForget F i G).app T).toFunctor.map
        (((strongTransIsoMk e h).hom.as.app T).toNatTrans.app x) =
      (e.hom.as.app T).toNatTrans.app x :=
  (rfl)

/-- The morphisms of `F` underlying the inverse of `strongTransIsoMk e h` are the components of the
inverse of `e`. -/
@[simp]
lemma framedMappingForget_app_map_strongTransIsoMk_inv
    {K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{v', max u' v'}} {φ ψ : K ⟶ framedMapping F i G}
    (e : φ ≫ framedMappingForget F i G ≅ ψ ≫ framedMappingForget F i G)
    (h : ∀ T (x : K.obj T), ((mappingRestrict F i).app T).toFunctor.map
        ((e.hom.as.app T).toNatTrans.app x) ≫ (framing ((ψ.app T).toFunctor.obj x)).hom =
      (framing ((φ.app T).toFunctor.obj x)).hom) (x : K.obj T) :
    ((framedMappingForget F i G).app T).toFunctor.map
        (((strongTransIsoMk e h).inv.as.app T).toNatTrans.app x) =
      (e.inv.as.app T).toNatTrans.app x :=
  (rfl)

end framedMapping

/-- If the fibre over `T` of the mapping pseudofunctor out of `N` has exactly one morphism between
any two objects, then forgetting the framing is an equivalence over `T`. This applies when `F` is a
stack for a topology in which the empty sieve covers `T ×_B N`, for instance for the empty scheme
and the Zariski topology. -/
lemma isEquivalence_framedMappingForget_app (T : LocallyDiscrete (Over B)ᵒᵖ)
    (h : ∀ x y : (mapping F N).obj T, Nonempty (Unique (x ⟶ y))) :
    ((framedMappingForget F i G).app T).toFunctor.IsEquivalence :=
  have : ((mappingPoint F N G).app T).toFunctor.IsEquivalence :=
    { faithful := terminal.faithful_app _ T
      full := ⟨fun {x y} _ ↦
        ⟨eqToHom (Subsingleton.elim x y), (h _ _).some.instSubsingleton.elim _ _⟩⟩
      essSurj := ⟨fun _ ↦ ⟨default, ⟨(h _ _).some.default, (h _ _).some.default,
        (h _ _).some.instSubsingleton.elim _ _, (h _ _).some.instSubsingleton.elim _ _⟩⟩⟩ }
  twoFiberProduct.isEquivalence_fst_app (mappingRestrict F i) (mappingPoint F N G) T

section Restrict

variable {N' : Over B} (j : N' ⟶ N) (k : N' ⟶ X) (h : j ≫ i = k) {G}
  {G' : F.obj (.mk (op N'.left))} (e : (F.map j.left.op.toLoc).toFunctor.obj G ≅ G')

/-- Restrict a framing along `i : N ⟶ X` to a framing along `k = j ≫ i : N' ⟶ X`, for an
identification `e` of the pullback of `G` along `j : N' ⟶ N` with `G'`. -/
@[expose]
noncomputable def framedMappingRestrict : framedMapping F i G ⟶ framedMapping F k G' :=
  twoFiberProduct.lift (mappingRestrict F k) (mappingPoint F N' G') (framedMappingForget F i G)
    (twoFiberProduct.snd (mappingRestrict F i) (mappingPoint F N G))
    (whiskerLeftIso _ (mappingRestrictComp F j i k h) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (twoFiberProduct.iso (mappingRestrict F i) (mappingPoint F N G)) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (mappingPointRestrictIso F j e))

/-- Restricting the framing does not change the underlying object. -/
noncomputable def framedMappingRestrictCompForget :
    framedMappingRestrict F i j k h e ≫ framedMappingForget F k G' ≅ framedMappingForget F i G :=
  twoFiberProduct.liftCompFst _ _ _ _ _

/-- The components of `framedMappingRestrictCompForget` are identities. -/
@[simp]
lemma framedMappingRestrictCompForget_hom_as_app_toNatTrans_app {T : LocallyDiscrete (Over B)ᵒᵖ}
    (x : (framedMapping F i G).obj T) :
    ((framedMappingRestrictCompForget F i j k h e).hom.as.app T).toNatTrans.app x =
      𝟙 (((framedMappingForget F i G).app T).toFunctor.obj x) :=
  (rfl)

/-- The components of the inverse of `framedMappingRestrictCompForget` are identities. -/
@[simp]
lemma framedMappingRestrictCompForget_inv_as_app_toNatTrans_app {T : LocallyDiscrete (Over B)ᵒᵖ}
    (x : (framedMapping F i G).obj T) :
    ((framedMappingRestrictCompForget F i j k h e).inv.as.app T).toNatTrans.app x =
      𝟙 (((framedMappingForget F i G).app T).toFunctor.obj x) :=
  (rfl)

/-- Restricting the framing does not change the underlying object. -/
@[simp]
lemma framedMappingForget_app_obj_framedMappingRestrict {T : LocallyDiscrete (Over B)ᵒᵖ}
    (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F k G').app T).toFunctor.obj
        (((framedMappingRestrict F i j k h e).app T).toFunctor.obj x) =
      ((framedMappingForget F i G).app T).toFunctor.obj x :=
  (rfl)

/-- Restricting the framing does not change the underlying morphism. -/
@[simp]
lemma framedMappingForget_app_map_framedMappingRestrict {T : LocallyDiscrete (Over B)ᵒᵖ}
    {x y : (framedMapping F i G).obj T} (f : x ⟶ y) :
    ((framedMappingForget F k G').app T).toFunctor.map
        (((framedMappingRestrict F i j k h e).app T).toFunctor.map f) =
      ((framedMappingForget F i G).app T).toFunctor.map f :=
  (rfl)

/-- The morphisms underlying the naturality isomorphisms of `framedMappingRestrict` are
identities. -/
@[simp]
lemma framedMappingForget_app_map_framedMappingRestrict_naturality_hom
    {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F k G').app T').toFunctor.map
        (((framedMappingRestrict F i j k h e).naturality g).hom.toNatTrans.app x) =
      𝟙 (((mapping F X).map g).toFunctor.obj
        (((framedMappingForget F i G).app T).toFunctor.obj x)) :=
  (rfl)

/-- The morphisms underlying the inverse naturality isomorphisms of `framedMappingRestrict` are
identities. -/
@[simp]
lemma framedMappingForget_app_map_framedMappingRestrict_naturality_inv
    {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F k G').app T').toFunctor.map
        (((framedMappingRestrict F i j k h e).naturality g).inv.toNatTrans.app x) =
      𝟙 (((mapping F X).map g).toFunctor.obj
        (((framedMappingForget F i G).app T).toFunctor.obj x)) :=
  (rfl)

/-- The restricted framing is the restriction along `j` of the framing, up to the comparison of the
restrictions along `i`, `j` and `j ≫ i`. -/
@[simp]
lemma framing_framedMappingRestrict_hom {T : LocallyDiscrete (Over B)ᵒᵖ}
    (x : (framedMapping F i G).obj T) :
    (framedMapping.framing (((framedMappingRestrict F i j k h e).app T).toFunctor.obj x)).hom =
      ((mappingRestrictComp F j i k h).hom.as.app T).toNatTrans.app _ ≫
        ((mappingRestrict F j).app T).toFunctor.map (framedMapping.framing x).hom ≫
          (mappingConstRestrictIso F j e T).hom := by
  -- The left side is the component at `x` of the `2`-cell given to `twoFiberProduct.lift`
  -- (`twoFiberProduct.liftIso_hom`), a composite of five whiskerings and associators. `simp` does
  -- not evaluate it, because the fibres of `framedMapping` are those of `twoFiberProduct` only by
  -- definition. So `change` states it evaluated: the two associators of `Cat` are identities.
  change ((mappingRestrictComp F j i k h).hom.as.app T).toNatTrans.app _ ≫ 𝟙 _ ≫
    ((mappingRestrict F j).app T).toFunctor.map (framedMapping.framing x).hom ≫ 𝟙 _ ≫
      (mappingConstRestrictIso F j e T).hom = _
  rw [Category.id_comp, Category.id_comp]

/-- `framing_framedMappingRestrict_hom`, for framings read through identifications `a` and `c` of
the pullbacks of `G` to `T ×_B N` and of `G'` to `T ×_B N'` with other objects, compared by `b`. -/
lemma framing_framedMappingRestrict_hom_comp {T : LocallyDiscrete (Over B)ᵒᵖ}
    (x : (framedMapping F i G).obj T) {W : (mapping F N).obj T} {W' : (mapping F N').obj T}
    (a : mappingConst F N G T ⟶ W) (b : ((mappingRestrict F j).app T).toFunctor.obj W ⟶ W')
    (c : mappingConst F N' G' T ⟶ W')
    (hc : (mappingConstRestrictIso F j e T).hom ≫ c =
      ((mappingRestrict F j).app T).toFunctor.map a ≫ b) :
    (framedMapping.framing (((framedMappingRestrict F i j k h e).app T).toFunctor.obj x)).hom ≫ c =
      ((mappingRestrictComp F j i k h).hom.as.app T).toNatTrans.app _ ≫
        ((mappingRestrict F j).app T).toFunctor.map ((framedMapping.framing x).hom ≫ a) ≫ b := by
  let R := ((mappingRestrict F j).app T).toFunctor
  -- `simp` proves the computation for an abstract `κ`. In the goal, `κ` ends in the restriction of
  -- the object underlying the restriction of `x`, which is `R.obj _` only by definition.
  have h' {Z} (κ : Z ⟶ R.obj _) : (κ ≫ R.map (framedMapping.framing x).hom ≫
      (mappingConstRestrictIso F j e T).hom) ≫ c =
        κ ≫ R.map ((framedMapping.framing x).hom ≫ a) ≫ b := by simp [R, hc]
  rw [framing_framedMappingRestrict_hom]
  exact h' _

/-- **Restriction of framings is equivariant.** Restricting a framing along `j : N' ⟶ N` takes the
action of an automorphism of the pullback of `G` to the action of its restriction. -/
@[simp]
lemma framedMappingRestrict_app_obj_smul {T : LocallyDiscrete (Over B)ᵒᵖ}
    (a : Aut (mappingConst F N G T)) (x : (framedMapping F i G).obj T) :
    ((framedMappingRestrict F i j k h e).app T).toFunctor.obj (a • x) =
      mappingConstAutRestrict F j e T a •
        ((framedMappingRestrict F i j k h e).app T).toFunctor.obj x := by
  -- By definition (`framedMapping.smul_def`), the right side is `mk` of a translated framing. The
  -- objects underlying both sides are the object underlying `x`, which `rw` does not see.
  refine (framedMapping.mk_framing _).symm.trans (congrArg (framedMapping.mk _) ?_)
  let R := ((mappingRestrict F j).app T).toFunctor
  let c := mappingConstRestrictIso F j e T
  exact Iso.eq_smul_of_hom_eq_map R (φ := framedMapping.framing x) (c := c)
    (framing_framedMappingRestrict_hom F i j k h e x)
    ((framing_framedMappingRestrict_hom F i j k h e (a • x)).trans
      (congrArg (fun φ ↦ _ ≫ R.map (Iso.hom φ) ≫ c.hom) (framedMapping.framing_smul a x)))
    (mappingConstAutRestrict_apply_asIso F j e T a)

/-- Restricting a framing along the identity of `N` does not change it, if the pullback of `G` along
the identity is identified with `G` by the unit comparison of `F`. -/
lemma framing_framedMappingRestrict_id_hom
    (e : (F.map (𝟙 N : N ⟶ N).left.op.toLoc).toFunctor.obj G ≅ G)
    (he : e.hom = (F.mapId' (𝟙 N : N ⟶ N).left.op.toLoc rfl).hom.toNatTrans.app G)
    {T : LocallyDiscrete (Over B)ᵒᵖ} (x : (framedMapping F i G).obj T) :
    (framedMapping.framing (((framedMappingRestrict F i (𝟙 N) i (Category.id_comp i) e).app
      T).toFunctor.obj x)).hom = (framedMapping.framing x).hom := by
  let ι := ((mappingRestrictId F N).hom.as.app T).toNatTrans
  let κ := ((mappingRestrictComp F (𝟙 N) i i (Category.id_comp i)).hom.as.app T).toNatTrans
  have h₁ : ((mappingRestrict F (𝟙 N)).app T).toFunctor.map (framedMapping.framing x).hom ≫
      ι.app _ = ι.app _ ≫ (framedMapping.framing x).hom := ι.naturality _
  have h₂ : κ.app (((framedMappingForget F i G).app T).toFunctor.obj x) ≫ ι.app _ = 𝟙 _ := by
    simp only [κ, ι, mappingRestrictComp_hom_as_app, mappingRestrictId_hom_as_app]
    exact F.mapComp'_hom_app_comp_mapId'_hom_app _ _ _ _
  rw [framing_framedMappingRestrict_hom, mappingConstRestrictIso_id_hom F e he]
  -- The restriction along the identity of the object underlying `x` is the value of a composite of
  -- strong transformations only by definition, so `rw` does not find `h₁` and `h₂` in the goal.
  exact (congrArg (κ.app _ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))

/-- **Restriction along the identity.** Restricting framings along the identity of `N` is
isomorphic to the identity, if the pullback of `G` along the identity is identified with `G` by the
unit comparison of `F`. -/
noncomputable def framedMappingRestrictId
    (e : (F.map (𝟙 N : N ⟶ N).left.op.toLoc).toFunctor.obj G ≅ G)
    (he : e.hom = (F.mapId' (𝟙 N : N ⟶ N).left.op.toLoc rfl).hom.toNatTrans.app G) :
    framedMappingRestrict F i (𝟙 N) i (Category.id_comp i) e ≅ 𝟙 (framedMapping F i G) :=
  framedMapping.strongTransIsoMk
    (framedMappingRestrictCompForget F i (𝟙 N) i (Category.id_comp i) e ≪≫ (λ_ _).symm) fun T x ↦ by
      rw [framing_framedMappingRestrict_id_hom F i e he x]
      -- The components of the isomorphism between the underlying objects are identities.
      change ((mappingRestrict F i).app T).toFunctor.map (𝟙 _ ≫ 𝟙 _) ≫
        (framedMapping.framing x).hom = _
      simp only [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The components of `framedMappingRestrictId` are the identity on the underlying objects. -/
@[simp]
lemma framedMappingForget_app_map_framedMappingRestrictId_hom
    (e : (F.map (𝟙 N : N ⟶ N).left.op.toLoc).toFunctor.obj G ≅ G)
    (he : e.hom = (F.mapId' (𝟙 N : N ⟶ N).left.op.toLoc rfl).hom.toNatTrans.app G)
    {T : LocallyDiscrete (Over B)ᵒᵖ} (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).app T).toFunctor.map
        (((framedMappingRestrictId F i e he).hom.as.app T).toNatTrans.app x) =
      𝟙 (((framedMappingForget F i G).app T).toFunctor.obj x) :=
  (framedMapping.framedMappingForget_app_map_strongTransIsoMk_hom _ _ x).trans
    (Category.comp_id _)

/-- The components of the inverse of `framedMappingRestrictId` are the identity on the underlying
objects. -/
@[simp]
lemma framedMappingForget_app_map_framedMappingRestrictId_inv
    (e : (F.map (𝟙 N : N ⟶ N).left.op.toLoc).toFunctor.obj G ≅ G)
    (he : e.hom = (F.mapId' (𝟙 N : N ⟶ N).left.op.toLoc rfl).hom.toNatTrans.app G)
    {T : LocallyDiscrete (Over B)ᵒᵖ} (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).app T).toFunctor.map
        (((framedMappingRestrictId F i e he).inv.as.app T).toNatTrans.app x) =
      𝟙 (((framedMappingForget F i G).app T).toFunctor.obj x) :=
  (framedMapping.framedMappingForget_app_map_strongTransIsoMk_inv _ _ x).trans
    (Category.comp_id _)

section Comp

variable {N'' : Over B} {G'' : F.obj (.mk (op N''.left))} (j' : N'' ⟶ N') (l : N'' ⟶ N)
  (hl : j' ≫ j = l) (k' : N'' ⟶ X) (h' : j' ≫ k = k')
  (e' : (F.map j'.left.op.toLoc).toFunctor.obj G' ≅ G'')
  (e'' : (F.map l.left.op.toLoc).toFunctor.obj G ≅ G'')
  (he : e''.hom = (F.mapComp' j.left.op.toLoc j'.left.op.toLoc l.left.op.toLoc
    (by rw [← hl]; rfl)).hom.toNatTrans.app G ≫
      (F.map j'.left.op.toLoc).toFunctor.map e.hom ≫ e'.hom)

include he in
/-- The framing after restricting along `j` and then along `j'` is given by the formula of
`framing_framedMappingRestrict_hom` for the composite `j' ≫ j = l`, for identifications `e`, `e'`
and `e''` which are compatible with the composition comparison of `F`. -/
lemma framing_framedMappingRestrict_framedMappingRestrict_hom {T : LocallyDiscrete (Over B)ᵒᵖ}
    (x : (framedMapping F i G).obj T) :
    (framedMapping.framing (((framedMappingRestrict F k j' k' h' e').app T).toFunctor.obj
        (((framedMappingRestrict F i j k h e).app T).toFunctor.obj x))).hom =
      ((mappingRestrictComp F l i k' (by rw [← hl, Category.assoc, h, h'])).hom.as.app
        T).toNatTrans.app _ ≫ ((mappingRestrict F l).app T).toFunctor.map
          (framedMapping.framing x).hom ≫ (mappingConstRestrictIso F l e'' T).hom := by
  let R' := ((mappingRestrict F j').app T).toFunctor
  let κ := ((mappingRestrictComp F j' j l hl).hom.as.app T).toNatTrans
  let E := ((framedMappingForget F i G).app T).toFunctor.obj x
  have h₁ : ((mappingRestrict F l).app T).toFunctor.map (framedMapping.framing x).hom ≫
      κ.app (mappingConst F N G T) = κ.app (((mappingRestrict F i).app T).toFunctor.obj E) ≫
        R'.map (((mappingRestrict F j).app T).toFunctor.map (framedMapping.framing x).hom) :=
    κ.naturality _
  have h₂ : ((mappingRestrictComp F j' k k' h').hom.as.app T).toNatTrans.app E ≫
      R'.map (((mappingRestrictComp F j i k h).hom.as.app T).toNatTrans.app E) =
      ((mappingRestrictComp F l i k' (by rw [← hl, Category.assoc, h, h'])).hom.as.app
        T).toNatTrans.app E ≫ κ.app (((mappingRestrict F i).app T).toFunctor.obj E) := by
    simp only [κ, mappingRestrictComp_hom_as_app]
    exact F.mapComp'_hom_app_comp_map_mapComp'_hom_app _ _ _ _ _ _ _ _ _ E
  rw [framing_framedMappingRestrict_hom, framing_framedMappingRestrict_hom,
    mappingConstRestrictIso_comp_hom F j e j' l hl e' e'' he]
  -- `key` proves the computation for abstract objects. In the goal, the object underlying the
  -- restriction of `x` along `j` is `E` only by definition, so `rw` does not find `h₁` and `h₂`.
  have key {a₁ a₂ a₃ a₄} {d₀ d₁ d₂ d₃} (c₁ : d₀ ⟶ R'.obj a₁) (c₂ : a₁ ⟶ a₂) (f : a₂ ⟶ a₃)
      (g : a₃ ⟶ a₄) (g' : R'.obj a₄ ⟶ d₃) (c₃ : d₀ ⟶ d₁) (f' : d₁ ⟶ d₂) (c₄ : d₁ ⟶ R'.obj a₂)
      (c₅ : d₂ ⟶ R'.obj a₃) (h₁ : f' ≫ c₅ = c₄ ≫ R'.map f) (h₂ : c₁ ≫ R'.map c₂ = c₃ ≫ c₄) :
      c₁ ≫ R'.map (c₂ ≫ f ≫ g) ≫ g' = c₃ ≫ f' ≫ c₅ ≫ R'.map g ≫ g' := by
    rw [reassoc_of% h₁, ← reassoc_of% h₂]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  exact key _ _ _ _ _ _ _ _ _ h₁ h₂

/-- **Restriction along a composite.** Restricting framings along a composite `j' ≫ j = l` is
isomorphic to restricting them along `j` and then along `j'`, for identifications `e`, `e'` and
`e''` which are compatible with the composition comparison of `F`. -/
noncomputable def framedMappingRestrictComp :
    framedMappingRestrict F i l k' (by rw [← hl, Category.assoc, h, h']) e'' ≅
      framedMappingRestrict F i j k h e ≫ framedMappingRestrict F k j' k' h' e' :=
  framedMapping.strongTransIsoMk
    (framedMappingRestrictCompForget F i l k' _ e'' ≪≫
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (framedMappingRestrictCompForget F k j' k' h' e') ≪≫
        framedMappingRestrictCompForget F i j k h e).symm) fun T x ↦ by
      refine Eq.trans ?_ (framing_framedMappingRestrict_hom F i l k' _ e'' x).symm
      refine Eq.trans ?_ (framing_framedMappingRestrict_framedMappingRestrict_hom F i j k h e j' l
        hl k' h' e' e'' he x)
      -- The components of the isomorphism between the underlying objects are identities.
      change ((mappingRestrict F k').app T).toFunctor.map (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ _ = _
      simp only [Category.comp_id, CategoryTheory.Functor.map_id]
      exact Category.id_comp _

/-- The components of `framedMappingRestrictComp` are the identity on the underlying objects. -/
@[simp]
lemma framedMappingForget_app_map_framedMappingRestrictComp_hom
    {T : LocallyDiscrete (Over B)ᵒᵖ} (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F k' G'').app T).toFunctor.map
        (((framedMappingRestrictComp F i j k h e j' l hl k' h' e' e'' he).hom.as.app
          T).toNatTrans.app x) =
      𝟙 (((framedMappingForget F i G).app T).toFunctor.obj x) := by
  refine (framedMapping.framedMappingForget_app_map_strongTransIsoMk_hom _ _ x).trans ?_
  -- The components of the associators and of `framedMappingRestrictCompForget` are identities.
  change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Category.comp_id]
  rfl

/-- The components of the inverse of `framedMappingRestrictComp` are the identity on the underlying
objects. -/
@[simp]
lemma framedMappingForget_app_map_framedMappingRestrictComp_inv
    {T : LocallyDiscrete (Over B)ᵒᵖ} (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F k' G'').app T).toFunctor.map
        (((framedMappingRestrictComp F i j k h e j' l hl k' h' e' e'' he).inv.as.app
          T).toNatTrans.app x) =
      𝟙 (((framedMappingForget F i G).app T).toFunctor.obj x) := by
  refine (framedMapping.framedMappingForget_app_map_strongTransIsoMk_inv _ _ x).trans ?_
  -- The components of the associators and of `framedMappingRestrictCompForget` are identities.
  change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Category.comp_id]
  rfl

end Comp

end Restrict

end Framed

end CategoryTheory.Pseudofunctor
