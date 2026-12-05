/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Map
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-!
# Morphisms of groupoid objects

A morphism `(X, R) ⟶ (X', R')` of groupoid objects in presheaves of sets is a pair of morphisms
`X ⟶ X'` and `R ⟶ R'` compatible with sources, targets and composition; it is then compatible with
identities. It induces a strong transformation between the pseudofunctors `U ↦ (X(U), R(U))`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.Hom`: morphisms of groupoid objects, with identities
  `Hom.id` and composites `Hom.comp`.
* `TauCeti.CategoryTheory.GroupoidObject.Hom.toPseudofunctorMap`: the induced strong transformation,
  compatible with identities and composites (`Hom.toPseudofunctorMapId`,
  `Hom.toPseudofunctorMapComp`).
* `TauCeti.CategoryTheory.GroupoidObject.Hom.isLocallyEssSurj_toPseudofunctorMap`: it is locally
  essentially surjective if `X ⟶ X'` is locally surjective.
* `TauCeti.CategoryTheory.GroupoidObject.Hom.exists_covering_homR_eq`: if it is a relative gerbe,
  then arrows of `R'` between images of sections of `X` lift locally to `R`.
* `CategoryTheory.Sheaf.MulActionSheaf.pointHom φ`: the morphism between the action groupoids on the
  point induced by a morphism `φ` of sheaves of groups.

## References

* [Stacks Project, Section 39.13](https://stacks.math.columbia.edu/tag/0230)
* [Stacks Project, Section 78.21](https://stacks.math.columbia.edu/tag/04Y3)
-/

public section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] (G G' : GroupoidObject.{w} C)

/-- A morphism of groupoid objects `(X, R) ⟶ (X', R')`: morphisms `X ⟶ X'` and `R ⟶ R'` compatible
with sources, targets and composition. -/
@[ext]
structure Hom where
  /-- The morphism on objects. -/
  homX : G.X ⟶ G'.X
  /-- The morphism on arrows. -/
  homR : G.R ⟶ G'.R
  /-- Compatibility with sources. -/
  s_homR ⦃U : Cᵒᵖ⦄ (r : G.R.obj U) : G'.s.app U (homR.app U r) = homX.app U (G.s.app U r)
  /-- Compatibility with targets. -/
  t_homR ⦃U : Cᵒᵖ⦄ (r : G.R.obj U) : G'.t.app U (homR.app U r) = homX.app U (G.t.app U r)
  /-- Compatibility with composition. -/
  homR_c ⦃U : Cᵒᵖ⦄ (r r' : G.R.obj U) (h : G.t.app U r = G.s.app U r') :
    homR.app U (G.c r r' h) =
      G'.c (homR.app U r) (homR.app U r') (by rw [t_homR, s_homR, h])

namespace Hom

variable {G G'} {G'' : GroupoidObject.{w} C} (F : Hom G G')

/-- A morphism of groupoid objects is compatible with identities. -/
@[simp]
lemma homR_e {U : Cᵒᵖ} (x : G.X.obj U) :
    F.homR.app U (G.e.app U x) = G'.e.app U (F.homX.app U x) := by
  let φ : (⟨F.homX.app U x⟩ : Fiber.{w} G' U) ⟶ ⟨F.homX.app U x⟩ :=
    ⟨F.homR.app U (G.e.app U x), by rw [F.s_homR, G.s_e], by rw [F.t_homR, G.t_e]⟩
  have hφ : φ ≫ φ = φ ≫ 𝟙 _ := by
    rw [Category.comp_id]
    refine Fiber.hom_ext ((F.homR_c _ _ (by rw [G.s_e, G.t_e])).symm.trans ?_)
    exact congrArg (F.homR.app U) (G.e_c' x _ (by rw [G.s_e, G.t_e]))
  exact congrArg Fiber.Hom.arr ((cancel_epi φ).1 hφ)

/-- The functor between the groupoids of sections over `a` induced by a morphism of groupoid
objects. -/
@[expose] def fiberFunctor (a : LocallyDiscrete Cᵒᵖ) :
    (toPseudofunctor.{w'} G).obj a ⥤ (toPseudofunctor.{w'} G').obj a where
  obj x := ⟨F.homX.app a.as x.as⟩
  map φ := ⟨F.homR.app a.as φ.arr, by rw [F.s_homR, φ.s_arr], by rw [F.t_homR, φ.t_arr]⟩
  map_id x := Fiber.hom_ext (F.homR_e x.as)
  map_comp φ ψ := Fiber.hom_ext (F.homR_c _ _ _)

/-- The strong transformation between the pseudofunctors of `G` and `G'` induced by a morphism of
groupoid objects. -/
@[expose] def toPseudofunctorMap : toPseudofunctor.{w'} G ⟶ toPseudofunctor.{w'} G' :=
  strongTransMk F.fiberFunctor
    (fun _ _ f x ↦ (congrArg (F.homX.app _) (toPseudofunctor_map_obj_as f x)).trans
      (NatTrans.naturality_apply F.homX f.as x.as))
    (fun _ _ f _ _ φ ↦ (congrArg (F.homR.app _) (toPseudofunctor_map_map_arr f φ)).trans
      (NatTrans.naturality_apply F.homR f.as φ.arr))
    (fun _ x ↦ (congrArg (F.homR.app _) (toPseudofunctor_mapId_hom_app_arr x)).trans (F.homR_e _))
    (fun _ _ _ f g x ↦ (congrArg (F.homR.app _) (toPseudofunctor_mapComp_hom_app_arr f g x)).trans
      (F.homR_e _))

/-- The naturality isomorphisms of `toPseudofunctorMap` are identity arrows. -/
lemma toPseudofunctorMap_naturality_hom_app_arr {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctorMap F).naturality f).hom.toNatTrans.app x).arr =
      G'.e.app b.as (F.homX.app b.as (((toPseudofunctor.{w'} G).map f).toFunctor.obj x).as) :=
  strongTransMk_naturality_hom_toNatTrans_app_arr _ _ _ _ _ f x

variable (G) in
/-- The identity morphism of a groupoid object. -/
@[expose, simps]
def id : Hom G G where
  homX := 𝟙 _
  homR := 𝟙 _
  s_homR _ _ := rfl
  t_homR _ _ := rfl
  homR_c _ _ _ _ := rfl

/-- The composite of two morphisms of groupoid objects. -/
@[expose, simps]
def comp (F' : Hom G' G'') : Hom G G'' where
  homX := F.homX ≫ F'.homX
  homR := F.homR ≫ F'.homR
  s_homR _ r := (F'.s_homR _).trans (congrArg (F'.homX.app _) (F.s_homR r))
  t_homR _ r := (F'.t_homR _).trans (congrArg (F'.homX.app _) (F.t_homR r))
  homR_c _ r r' h := (congrArg (F'.homR.app _) (F.homR_c r r' h)).trans (F'.homR_c _ _ _)

variable (G) in
/-- The strong transformation induced by the identity morphism is the identity. -/
def toPseudofunctorMapId :
    (Hom.id G).toPseudofunctorMap.{w'} ≅ 𝟙 (toPseudofunctor.{w'} G) := by
  refine StrongTrans.isoMk (fun _ ↦ Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦ Fiber.hom_ext <|
      (toPseudofunctor_comp_arr_of_left _ rfl).trans <| Eq.trans ?_
        (toPseudofunctor_comp_arr_of_right _ (toPseudofunctor_map_map_arr_of_eq _ rfl)).symm)
  rw [toPseudofunctorMap_naturality_hom_app_arr]
  simp

/-- The strong transformation induced by a composite is the composite of the induced strong
transformations. -/
def toPseudofunctorMapComp (F' : Hom G' G'') :
    (F.comp F').toPseudofunctorMap.{w'} ≅
      F.toPseudofunctorMap.{w'} ≫ F'.toPseudofunctorMap.{w'} := by
  refine StrongTrans.isoMk (fun _ ↦ Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦ Fiber.hom_ext <|
      (toPseudofunctor_comp_arr_of_left _ rfl).trans <| Eq.trans ?_
        (toPseudofunctor_comp_arr_of_right _ (toPseudofunctor_map_map_arr_of_eq _ rfl)).symm)
  have h {c : LocallyDiscrete Cᵒᵖ} {y y' : (toPseudofunctor.{w'} G').obj c} (φ : y ⟶ y') :
      ((F'.toPseudofunctorMap.{w'}.app c).toFunctor.map φ).arr = F'.homR.app c.as φ.arr :=
    rfl
  rw [toPseudofunctorMap_naturality_hom_app_arr, StrongTrans.comp_naturality_hom_app]
  refine (toPseudofunctor_comp_arr_of_left _ ((h _).trans ((congrArg _
    (toPseudofunctorMap_naturality_hom_app_arr F f x)).trans (F'.homR_e _)))).trans ?_
  rw [toPseudofunctorMap_naturality_hom_app_arr]
  exact congrArg (fun y ↦ G''.e.app _ (F'.homX.app _ y)) <|
    (toPseudofunctor_map_obj_as f _).trans <|
      (NatTrans.naturality_apply F.homX f.as x.as).symm.trans
        (congrArg _ (toPseudofunctor_map_obj_as f x).symm)

/-- If `X ⟶ X'` is locally surjective, then the induced strong transformation is locally essentially
surjective. -/
lemma isLocallyEssSurj_toPseudofunctorMap (J : GrothendieckTopology C)
    [Presheaf.IsLocallySurjective J F.homX] : (toPseudofunctorMap.{w'} F).IsLocallyEssSurj J where
  exists_covering_lift y :=
    ⟨_, Presheaf.imageSieve_mem J F.homX y.as, fun _ f ⟨x, hx⟩ ↦
      ⟨⟨x⟩, ⟨eqToIso (Fiber.ext (hx.trans (toPseudofunctor_map_obj_as f.op.toLoc y).symm))⟩⟩⟩

/-- If the strong transformation induced by `F` is a relative gerbe, then an arrow of `G'` between
the images of `x` and `x'` lifts locally to an arrow of `G` between the restrictions of `x` and
`x'`. -/
lemma exists_covering_homR_eq {J : GrothendieckTopology C}
    [(toPseudofunctorMap.{w'} F).IsRelativeGerbe J] {U : C} (x x' : G.X.obj (op U))
    (r' : G'.R.obj (op U)) (hs : G'.s.app _ r' = F.homX.app _ x)
    (ht : G'.t.app _ r' = F.homX.app _ x') :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ r : G.R.obj (op V),
      F.homR.app _ r = G'.R.map f.op r' ∧ G.s.app _ r = G.X.map f.op x ∧
        G.t.app _ r = G.X.map f.op x' := by
  let φ : (toPseudofunctorMap.{w'} F |>.app (.mk (op U))).toFunctor.obj ⟨x⟩ ⟶
    (toPseudofunctorMap.{w'} F |>.app (.mk (op U))).toFunctor.obj ⟨x'⟩ := ⟨r', hs, ht⟩
  obtain ⟨R, hR, h⟩ := StrongTrans.IsRelativeGerbe.exists_covering_liftIso (J := J) (asIso φ)
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨a, ha⟩ := h f hf
  refine ⟨a.hom.arr, ?_, a.hom.s_arr.trans (toPseudofunctor_map_obj_as f.op.toLoc _),
    a.hom.t_arr.trans (toPseudofunctor_map_obj_as f.op.toLoc _)⟩
  have h₁ : ((toPseudofunctorMap F).app (.mk (op V))).toFunctor.map a.hom ≫
      ((toPseudofunctorMap F).naturality f.op.toLoc).hom.toNatTrans.app ⟨x'⟩ =
      ((toPseudofunctorMap F).naturality f.op.toLoc).hom.toNatTrans.app ⟨x⟩ ≫
        ((toPseudofunctor.{w'} G').map f.op.toLoc).toFunctor.map φ :=
    (Iso.eq_comp_inv ((Cat.Hom.toNatIso ((toPseudofunctorMap F).naturality f.op.toLoc)).app
      ⟨x'⟩)).1 (ha.trans (Category.assoc _ _ _).symm)
  exact (toPseudofunctor_comp_arr_of_right _ (F.toPseudofunctorMap_naturality_hom_app_arr
    f.op.toLoc _)).symm.trans <| (congrArg Fiber.Hom.arr h₁).trans <|
      (toPseudofunctor_comp_arr_of_left _ (F.toPseudofunctorMap_naturality_hom_app_arr
        f.op.toLoc _)).trans (toPseudofunctor_map_map_arr f.op.toLoc φ)

end Hom

end TauCeti.CategoryTheory.GroupoidObject

namespace CategoryTheory.Sheaf.MulActionSheaf

open TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A morphism `φ : H ⟶ G` of sheaves of groups induces a morphism from the action groupoid of `H`
on the point to the action groupoid of `G` on the point, given by `φ` on arrows. -/
@[expose] def pointHom {H G : Sheaf J GrpCat.{w}} (φ : H ⟶ G) :
    GroupoidObject.Hom (point H).actionGroupoid (point G).actionGroupoid where
  homX := 𝟙 _
  homR :=
    { app U := ↾fun a ↦ (φ.hom.app U a.1, a.2)
      naturality _ _ f := by
        ext a
        · exact NatTrans.naturality_apply φ.hom f a.1
        · rfl }
  s_homR _ _ := rfl
  t_homR _ _ := rfl
  homR_c U r r' _ := Prod.ext (map_mul (φ.hom.app U).hom r'.1 r.1) rfl

/-- The identity of a sheaf of groups induces the identity of its action groupoid on the point. -/
lemma pointHom_id (G : Sheaf J GrpCat.{w}) :
    pointHom (𝟙 G) = GroupoidObject.Hom.id (point G).actionGroupoid :=
  rfl

/-- The morphism of action groupoids on the point induced by a composite is the composite of the
induced morphisms. -/
lemma pointHom_comp {H G K : Sheaf J GrpCat.{w}} (φ : H ⟶ G) (ψ : G ⟶ K) :
    pointHom (φ ≫ ψ) = (pointHom φ).comp (pointHom ψ) :=
  rfl

end CategoryTheory.Sheaf.MulActionSheaf
