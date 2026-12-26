/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Sites.Descent.Mapping.Basic
import TauCeti.CategoryTheory.Aut.Conjugation
import TauCeti.CategoryTheory.Bicategory.Functor.Cat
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
  pullback of `G` (`framedMappingRestrict_app_obj_smul`).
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

private lemma fiberProductSnd_comp {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    (Over.fiberProductSnd N T.as.unop).op.toLoc ≫
        (((Over.fiberProduct B).obj N).map g.as.unop).op.toLoc =
      (Over.fiberProductSnd N T'.as.unop).op.toLoc := by
  rw [← Quiver.Hom.comp_toLoc, ← op_comp, Over.fiberProduct_obj_map_comp_fiberProductSnd]

/-- The pullback of `G` to `T' ×_B N` is the pullback along `T' ⟶ T` of its pullback to `T ×_B N`,
by the composition comparison of `F`. -/
noncomputable def mappingConstIso {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    mappingConst F N G T' ≅ ((mapping F N).map g).toFunctor.obj (mappingConst F N G T) :=
  (Cat.Hom.toNatIso (F.mapComp' (Over.fiberProductSnd N T.as.unop).op.toLoc
    (((Over.fiberProduct B).obj N).map g.as.unop).op.toLoc
    (Over.fiberProductSnd N T'.as.unop).op.toLoc (fiberProductSnd_comp N g))).app G

/-- The comparison `mappingConstIso` is a composition comparison of `F`. -/
lemma mappingConstIso_hom {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    (mappingConstIso F N G g).hom =
      (F.mapComp' (Over.fiberProductSnd N T.as.unop).op.toLoc
        (((Over.fiberProduct B).obj N).map g.as.unop).op.toLoc
        (Over.fiberProductSnd N T'.as.unop).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp,
          Over.fiberProduct_obj_map_comp_fiberProductSnd])).hom.toNatTrans.app G :=
  (rfl)

/-- The inverse of `mappingConstIso` is an inverse composition comparison of `F`. -/
lemma mappingConstIso_inv {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    (mappingConstIso F N G g).inv =
      (F.mapComp' (Over.fiberProductSnd N T.as.unop).op.toLoc
        (((Over.fiberProduct B).obj N).map g.as.unop).op.toLoc
        (Over.fiberProductSnd N T'.as.unop).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp,
          Over.fiberProduct_obj_map_comp_fiberProductSnd])).inv.toNatTrans.app G :=
  (rfl)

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
        (fiberProductSnd_comp N f) _ (fiberProductSnd_comp N g) G).symm)

/-- Over `T`, the point given by `G` is the constant functor at the pullback of `G`. -/
@[simp]
lemma mappingPoint_app_toFunctor (T : LocallyDiscrete (Over B)ᵒᵖ) :
    ((mappingPoint F N G).app T).toFunctor = (Functor.const _).obj (mappingConst F N G T) :=
  Stack.terminal.point_app_toFunctor _ _ _ _ T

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

private lemma commSq_fiberProductSnd (T : LocallyDiscrete (Over B)ᵒᵖ) :
    CommSq (Over.fiberProductSnd N T.as.unop).op.toLoc j.left.op.toLoc
      (((Over.fiberProduct B).map j).app T.as.unop).op.toLoc
      (Over.fiberProductSnd N' T.as.unop).op.toLoc :=
  ⟨by rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.comp_toLoc, ← op_comp, ← op_comp,
    Over.fiberProduct_map_app_comp_fiberProductSnd]⟩

/-- The restriction along `j : N' ⟶ N` of the pullback of `G` to `T ×_B N` is the pullback of `G'`
to `T ×_B N'`, for an identification `e` of the pullback of `G` along `j` with `G'`. -/
noncomputable def mappingConstRestrictIso (T : LocallyDiscrete (Over B)ᵒᵖ) :
    ((mappingRestrict F j).app T).toFunctor.obj (mappingConst F N G T) ≅ mappingConst F N' G' T :=
  (Cat.Hom.toNatIso (F.isoMapOfCommSq (commSq_fiberProductSnd j T))).app G ≪≫
    (F.map (Over.fiberProductSnd N' T.as.unop).op.toLoc).toFunctor.mapIso e

/-- The identification `mappingConstRestrictIso` is the comparison of `F` for the commutative square
formed by the projections to `N` and `N'`, followed by the pullback of `e`. -/
lemma mappingConstRestrictIso_hom (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingConstRestrictIso F j e T).hom =
      (F.isoMapOfCommSq (t := (Over.fiberProductSnd N T.as.unop).op.toLoc) (l := j.left.op.toLoc)
        (r := (((Over.fiberProduct B).map j).app T.as.unop).op.toLoc)
        (b := (Over.fiberProductSnd N' T.as.unop).op.toLoc)
        ⟨by rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.comp_toLoc, ← op_comp, ← op_comp,
          Over.fiberProduct_map_app_comp_fiberProductSnd]⟩).hom.toNatTrans.app G ≫
        (F.map (Over.fiberProductSnd N' T.as.unop).op.toLoc).toFunctor.map e.hom :=
  (rfl)

/-- The inverse of `mappingConstRestrictIso` is the pullback of the inverse of `e`, followed by the
inverse comparison of `F` for the commutative square formed by the projections to `N` and `N'`. -/
lemma mappingConstRestrictIso_inv (T : LocallyDiscrete (Over B)ᵒᵖ) :
    (mappingConstRestrictIso F j e T).inv =
      (F.map (Over.fiberProductSnd N' T.as.unop).op.toLoc).toFunctor.map e.inv ≫
        (F.isoMapOfCommSq (t := (Over.fiberProductSnd N T.as.unop).op.toLoc) (l := j.left.op.toLoc)
          (r := (((Over.fiberProduct B).map j).app T.as.unop).op.toLoc)
          (b := (Over.fiberProductSnd N' T.as.unop).op.toLoc)
          ⟨by rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.comp_toLoc, ← op_comp, ← op_comp,
            Over.fiberProduct_map_app_comp_fiberProductSnd]⟩).inv.toNatTrans.app G :=
  (rfl)

/-- The identifications `mappingConstRestrictIso` are compatible with base change in `T`. -/
lemma mappingConstRestrictIso_naturality {T T' : LocallyDiscrete (Over B)ᵒᵖ} (g : T ⟶ T') :
    (mappingConstRestrictIso F j e T').hom ≫ (mappingConstIso F N' G' g).hom =
      (((mappingRestrict F j).app T').toFunctor.map (mappingConstIso F N G g).hom ≫
        ((mappingRestrict F j).naturality g).hom.toNatTrans.app (mappingConst F N G T)) ≫
          ((mapping F N').map g).toFunctor.map (mappingConstRestrictIso F j e T).hom := by
  have h := F.isoMapOfCommSq_hom_whiskerLeft_mapComp'_app (commSq_fiberProductSnd j T)
    (CommSq.mk ((NatTrans.op ((Over.fiberProduct B).map j)).naturality g.as)).toLoc
    (commSq_fiberProductSnd j T') (fiberProductSnd_comp N g) (fiberProductSnd_comp N' g) G
  have h' := (F.mapComp' _ _ _ (fiberProductSnd_comp N' g)).hom.toNatTrans.naturality e.hom
  have key := h =≫ (F.map _).toFunctor.map ((F.map _).toFunctor.map e.hom)
  simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map] at h' key
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp] at key
  rw [mappingConstRestrictIso_hom, mappingConstRestrictIso_hom, mappingConstIso_hom,
    mappingConstIso_hom, mappingRestrict_naturality, Category.assoc]
  -- The fibres and pullback functors of `mapping F N'` are those of `F` only by definition, so
  -- `rw` does not find the remaining composites of the goal.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans key)

/-- The restriction along `j : N' ⟶ N` of the point given by `G` is the point given by `G'`, for an
identification `e` of the pullback of `G` along `j` with `G'`. -/
noncomputable def mappingPointRestrictIso :
    mappingPoint F N G ≫ mappingRestrict F j ≅ mappingPoint F N' G' :=
  Pseudofunctor.StrongTrans.isoMk
    (fun T ↦ Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ mappingConstRestrictIso F j e T)
      (fun _ ↦ by
        -- Both points are constant functors, by definition of `terminal.point`.
        change ((mappingRestrict F j).app T).toFunctor.map (𝟙 (mappingConst F N G T)) ≫
          (mappingConstRestrictIso F j e T).hom =
            (mappingConstRestrictIso F j e T).hom ≫ 𝟙 (mappingConst F N' G' T)
        simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])))
    (fun g ↦ by
      ext
      rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      exact mappingConstRestrictIso_naturality F j e g)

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
@[expose]
noncomputable def framing (x : (framedMapping F i G).obj T) :
    ((mappingRestrict F i).app T).toFunctor.obj
        (((framedMappingForget F i G).app T).toFunctor.obj x) ≅ mappingConst F N G T :=
  x.iso

/-- The framed object given by an object `E` and a framing `φ` of `E`. -/
@[expose]
noncomputable def mk (E : (mapping F X).obj T)
    (φ : ((mappingRestrict F i).app T).toFunctor.obj E ≅ mappingConst F N G T) :
    (framedMapping F i G).obj T :=
  ⟨E, default, φ⟩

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

/-- A framed object is given by its underlying object and its framing. -/
@[simp]
lemma mk_framing (x : (framedMapping F i G).obj T) :
    mk (((framedMappingForget F i G).app T).toFunctor.obj x) (framing x) = x := by
  obtain ⟨E, s, φ⟩ := x
  obtain rfl := Subsingleton.elim s default
  rfl

variable (F i G T) in
/-- A morphism of framed objects is determined by the underlying morphism. -/
instance faithful_framedMappingForget_app :
    ((framedMappingForget F i G).app T).toFunctor.Faithful :=
  have : ((mappingPoint F N G).app T).toFunctor.Faithful :=
    ⟨fun _ ↦ Subsingleton.elim (α := _ ⟶ _) _ _⟩
  twoFiberProduct.faithful_fst_app (mappingRestrict F i) (mappingPoint F N G) T

/-- A morphism between the underlying objects is a morphism of framed objects if and only if it
is compatible with the framings. -/
lemma exists_map_eq_iff {x y : (framedMapping F i G).obj T}
    (a : ((framedMappingForget F i G).app T).toFunctor.obj x ⟶
      ((framedMappingForget F i G).app T).toFunctor.obj y) :
    (∃ f : x ⟶ y, ((framedMappingForget F i G).app T).toFunctor.map f = a) ↔
      ((mappingRestrict F i).app T).toFunctor.map a ≫ (framing y).hom = (framing x).hom := by
  refine ⟨?_, fun h ↦ ⟨⟨a, eqToHom (Subsingleton.elim _ _), ?_⟩, rfl⟩⟩
  · rintro ⟨f, rfl⟩
    exact f.w.trans (Category.comp_id _)
  · exact h.trans (Category.comp_id _).symm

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

/-- The framing of the pullback of a framed object along `T' ⟶ T` is the pullback of its framing, up
to the comparisons of the restriction to `N` and of the pullbacks of `G`. -/
lemma framing_map_obj (g : T ⟶ T') (x : (framedMapping F i G).obj T) :
    (framing (((framedMapping F i G).map g).toFunctor.obj x)).hom =
      ((mappingRestrict F i).naturality g).hom.toNatTrans.app _ ≫
        ((mapping F N).map g).toFunctor.map (framing x).hom ≫ (mappingConstIso F N G g).inv :=
  (rfl)

/-- `framing_map_obj`, for framings read through identifications `a` and `c` of the pullbacks of `G`
to `T ×_B N` and `T' ×_B N` with other objects. If `b` compares `a` with `c`, then the framing of
the pullback, followed by `c`, is the pullback of the framing followed by `a`, followed by `b`. -/
lemma framing_map_obj_hom_comp (g : T ⟶ T') (x : (framedMapping F i G).obj T)
    {W : (mapping F N).obj T} {W' : (mapping F N).obj T'} (a : mappingConst F N G T ⟶ W)
    (b : ((mapping F N).map g).toFunctor.obj W ⟶ W') (c : mappingConst F N G T' ⟶ W')
    (h : (mappingConstIso F N G g).hom ≫ ((mapping F N).map g).toFunctor.map a ≫ b = c) :
    (framing (((framedMapping F i G).map g).toFunctor.obj x)).hom ≫ c =
      ((mappingRestrict F i).naturality g).hom.toNatTrans.app _ ≫
        ((mapping F N).map g).toFunctor.map ((framing x).hom ≫ a) ≫ b := by
  let M := ((mapping F N).map g).toFunctor
  let e := mappingConstIso F N G g
  have h' {Z} (ν : Z ⟶ M.obj _) : (ν ≫ M.map (framing x).hom ≫ e.inv) ≫ e.hom ≫ M.map a ≫ b =
      ν ≫ M.map ((framing x).hom ≫ a) ≫ b := by simp
  rw [← h]
  exact h' _

/-- The automorphisms of the pullback of `G` to `T ×_B N` act on framed objects over `T` by
composition with the framing. -/
noncomputable instance : MulAction (Aut (mappingConst F N G T)) ((framedMapping F i G).obj T) where
  smul g x := mk _ (framing x ≪≫ g.asIso)
  one_smul x := (congrArg (mk _) (Iso.trans_refl _)).trans (mk_framing x)
  mul_smul _ _ _ := congrArg (mk _) (Iso.trans_assoc _ _ _).symm

/-- The action changes the framing and keeps the underlying object. -/
lemma smul_def (g : Aut (mappingConst F N G T)) (x : (framedMapping F i G).obj T) :
    g • x = mk (((framedMappingForget F i G).app T).toFunctor.obj x) (framing x ≪≫ g.asIso) :=
  (rfl)

/-- The action does not change the underlying object. -/
@[simp]
lemma framedMappingForget_app_obj_smul (g : Aut (mappingConst F N G T))
    (x : (framedMapping F i G).obj T) :
    ((framedMappingForget F i G).app T).toFunctor.obj (g • x) =
      ((framedMappingForget F i G).app T).toFunctor.obj x :=
  (rfl)

/-- The action composes the framing with the automorphism. -/
@[simp]
lemma framing_smul (g : Aut (mappingConst F N G T)) (x : (framedMapping F i G).obj T) :
    framing (g • x) = framing x ≪≫ g.asIso :=
  (rfl)

/-- The action, read through an identification `m` of the pullback of `G` with an object `W`: the
conjugate of an automorphism `a` of `W` composes the framing followed by `m` with `a`. -/
lemma framing_autMulEquivOfIso_smul_hom_comp {W : (mapping F N).obj T}
    (m : mappingConst F N G T ≅ W) (a : Aut W) (x : (framedMapping F i G).obj T) :
    (framing (Aut.autMulEquivOfIso m.symm a • x)).hom ≫ m.hom =
      ((framing x).hom ≫ m.hom) ≫ a.asIso.hom := by
  have h : (framing x ≪≫ (Aut.autMulEquivOfIso m.symm a).asIso).hom ≫ m.hom =
      ((framing x).hom ≫ m.hom) ≫ a.asIso.hom := by simp
  rw [← h]
  exact congrArg (fun φ : (((mappingRestrict F i).app T).toFunctor.obj
    (((framedMappingForget F i G).app T).toFunctor.obj x) ≅ mappingConst F N G T) ↦
      φ.hom ≫ m.hom) (framing_smul _ x)

/-- The action on framed objects is compatible with pullback along `T' ⟶ T`. -/
lemma map_obj_smul (g : T ⟶ T') (a : Aut (mappingConst F N G T)) (x : (framedMapping F i G).obj T) :
    ((framedMapping F i G).map g).toFunctor.obj (a • x) =
      mappingConstAutMap F N G g a • ((framedMapping F i G).map g).toFunctor.obj x := by
  let M := ((mapping F N).map g).toFunctor
  let c := mappingConstIso F N G g
  have h {Z} (ν : Z ⟶ M.obj _) : ν ≫ M.map ((framing x).hom ≫ a.asIso.hom) ≫ c.inv =
      (ν ≫ M.map (framing x).hom ≫ c.inv) ≫ c.hom ≫ M.map a.asIso.hom ≫ c.inv := by simp
  -- The objects underlying both sides are the pullback of the object underlying `x`.
  refine (mk_framing _).symm.trans (congrArg (mk _) (Iso.ext ?_))
  exact (framing_map_obj g (a • x)).trans ((h _).trans
    (congrArg (· ≫ _) (framing_map_obj g x)).symm)

/-- An isomorphism of framed objects, from an isomorphism of the underlying objects which is
compatible with the framings. -/
noncomputable def isoMk {x y : (framedMapping F i G).obj T}
    (a : ((framedMappingForget F i G).app T).toFunctor.obj x ≅
      ((framedMappingForget F i G).app T).toFunctor.obj y)
    (h : ((mappingRestrict F i).app T).toFunctor.map a.hom ≫ (framing y).hom = (framing x).hom) :
    x ≅ y :=
  CategoricalPullback.mkIso a (eqToIso (Subsingleton.elim _ _)) (h.trans (Category.comp_id _).symm)

/-- The isomorphism underlying `isoMk a h` is `a`. -/
@[simp]
lemma framedMappingForget_app_mapIso_isoMk {x y : (framedMapping F i G).obj T}
    (a : ((framedMappingForget F i G).app T).toFunctor.obj x ≅
      ((framedMappingForget F i G).app T).toFunctor.obj y)
    (h : ((mappingRestrict F i).app T).toFunctor.map a.hom ≫ (framing y).hom = (framing x).hom) :
    ((framedMappingForget F i G).app T).toFunctor.mapIso (isoMk a h) = a :=
  Iso.ext rfl

/-- **The action on framings is simply transitive.** For framed objects `x` and `y` over `T` and an
isomorphism `a` between their underlying objects, there is exactly one automorphism `g` of the
pullback of `G` to `T ×_B N` such that `a` is an isomorphism of framed objects from `g • x` to
`y`. -/
theorem existsUnique_smul_iso (x y : (framedMapping F i G).obj T)
    (a : ((framedMappingForget F i G).app T).toFunctor.obj x ≅
      ((framedMappingForget F i G).app T).toFunctor.obj y) :
    ∃! g : Aut (mappingConst F N G T), ∃ e : g • x ≅ y,
      ((framedMappingForget F i G).app T).toFunctor.mapIso e = a := by
  refine ⟨.of ((framing x).symm ≪≫ ((mappingRestrict F i).app T).toFunctor.mapIso a ≪≫ framing y),
    ⟨isoMk a (Iso.hom_inv_id_assoc (framing x) _).symm, framedMappingForget_app_mapIso_isoMk _ _⟩,
    fun g ⟨e, he⟩ ↦ ?_⟩
  have h := (exists_map_eq_iff (x := g • x) a.hom).1 ⟨e.hom, congrArg Iso.hom he⟩
  exact Aut.ext (Iso.ext ((Iso.eq_inv_comp _).2 h.symm))

end framedMapping

/-- If the fibre over `T` of the mapping pseudofunctor out of `N` has exactly one morphism between
any two objects, then forgetting the framing is an equivalence over `T`. This applies when
`T ×_B N` is empty and `F` is a stack. -/
lemma isEquivalence_framedMappingForget_app (T : LocallyDiscrete (Over B)ᵒᵖ)
    (h : ∀ x y : (mapping F N).obj T, Nonempty (Unique (x ⟶ y))) :
    ((framedMappingForget F i G).app T).toFunctor.IsEquivalence :=
  have : ((mappingPoint F N G).app T).toFunctor.IsEquivalence :=
    { faithful := ⟨fun _ ↦ Subsingleton.elim (α := _ ⟶ _) _ _⟩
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

/-- The restricted framing is the restriction along `j` of the framing, up to the comparison of the
restrictions along `i`, `j` and `j ≫ i`. -/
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
  have h' {Z} (κ : Z ⟶ R.obj _) : (κ ≫ R.map (framedMapping.framing x).hom ≫
      (mappingConstRestrictIso F j e T).hom) ≫ c =
        κ ≫ R.map ((framedMapping.framing x).hom ≫ a) ≫ b := by simp [R, hc]
  rw [framing_framedMappingRestrict_hom]
  exact h' _

/-- **Restriction of framings is equivariant.** Restricting a framing along `j : N' ⟶ N` takes the
action of an automorphism of the pullback of `G` to the action of its restriction. -/
lemma framedMappingRestrict_app_obj_smul {T : LocallyDiscrete (Over B)ᵒᵖ}
    (a : Aut (mappingConst F N G T)) (x : (framedMapping F i G).obj T) :
    ((framedMappingRestrict F i j k h e).app T).toFunctor.obj (a • x) =
      mappingConstAutRestrict F j e T a •
        ((framedMappingRestrict F i j k h e).app T).toFunctor.obj x := by
  let R := ((mappingRestrict F j).app T).toFunctor
  let c := mappingConstRestrictIso F j e T
  have h' {Z} (κ : Z ⟶ R.obj _) : κ ≫ R.map ((framedMapping.framing x).hom ≫ a.asIso.hom) ≫ c.hom =
      (κ ≫ R.map (framedMapping.framing x).hom ≫ c.hom) ≫ c.inv ≫ R.map a.asIso.hom ≫ c.hom := by
    simp
  -- The objects underlying both sides are the object underlying `x`.
  refine (framedMapping.mk_framing _).symm.trans (congrArg (framedMapping.mk _) (Iso.ext ?_))
  exact (framing_framedMappingRestrict_hom F i j k h e (a • x)).trans ((h' _).trans
    (congrArg (· ≫ _) (framing_framedMappingRestrict_hom F i j k h e x)).symm)

end Restrict

end Framed

end CategoryTheory.Pseudofunctor
