/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Map
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Homotopy
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Restriction

/-!
# Strong transformations induced by morphisms of groupoid objects

A morphism `(X, R) ⟶ (X', R')` of groupoid objects in presheaves of sets
(`TauCeti.CategoryTheory.GroupoidObject.Hom`) induces a strong transformation between the
pseudofunctors `U ↦ (X(U), R(U))`. The invertible modifications between two such strong
transformations are the homotopies between the morphisms, and the strong transformation has fully
faithful components if and only if `(X, R)` is the restriction of `(X', R')` along `X ⟶ X'`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.Hom.toPseudofunctorMap`: the induced strong transformation,
  compatible with identities and composites (`Hom.toPseudofunctorMapId`,
  `Hom.toPseudofunctorMapComp`).
* `TauCeti.CategoryTheory.GroupoidObject.Hom.ofObjectsCompToPseudofunctorMapIso`: it is compatible
  with the inclusions of the sections of `X` and `X'`.
* `TauCeti.CategoryTheory.GroupoidObject.Hom.isLocallyEssSurj_toPseudofunctorMap`: it is locally
  essentially surjective if `X ⟶ X'` is locally surjective.
* `TauCeti.CategoryTheory.GroupoidObject.Hom.exists_covering_homR_eq`: if it is a relative gerbe,
  then arrows of `R'` between images of sections of `X` lift locally to `R`.
* `TauCeti.CategoryTheory.GroupoidObject.Homotopy.equivToPseudofunctorMapIso`: homotopies between
  `F` and `F'` are the same as invertible modifications between the induced strong transformations.
* `TauCeti.CategoryTheory.GroupoidObject.Hom.isRestriction_iff_nonempty_fullyFaithful`: the
  components are fully faithful if and only if `F` is a restriction.
* `TauCeti.CategoryTheory.GroupoidObject.Hom.isLocalEquivalence_iff`: `F` is a local equivalence if
  and only if it is a restriction and the induced strong transformation is locally essentially
  surjective.

## References

* [Stacks Project, Section 39.13](https://stacks.math.columbia.edu/tag/0230)
* [Stacks Project, Section 78.21](https://stacks.math.columbia.edu/tag/04Y3)
-/

public section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {G G' G'' : GroupoidObject.{w} C}

namespace Hom

variable (F : Hom G G')

/-- The functor between the groupoids of sections over `a` induced by a morphism of groupoid
objects. -/
def fiberFunctor (a : LocallyDiscrete Cᵒᵖ) :
    (toPseudofunctor.{w'} G).obj a ⥤ (toPseudofunctor.{w'} G').obj a where
  obj x := ⟨F.homX.app a.as x.as⟩
  map φ := ⟨F.homR.app a.as φ.arr, by rw [F.s_homR, φ.s_arr], by rw [F.t_homR, φ.t_arr]⟩
  map_id x := Fiber.hom_ext (F.homR_e x.as)
  map_comp φ ψ := Fiber.hom_ext (F.homR_c _ _ _)

/-- The strong transformation between the pseudofunctors of `G` and `G'` induced by a morphism of
groupoid objects. -/
def toPseudofunctorMap : toPseudofunctor.{w'} G ⟶ toPseudofunctor.{w'} G' :=
  strongTransMk F.fiberFunctor
    (fun _ _ f x ↦ (congrArg (F.homX.app _) (toPseudofunctor_map_obj_as f x)).trans
      (NatTrans.naturality_apply F.homX f.as x.as))
    (fun _ _ f _ _ φ ↦ (congrArg (F.homR.app _) (toPseudofunctor_map_map_arr f φ)).trans
      (NatTrans.naturality_apply F.homR f.as φ.arr))
    (fun _ x ↦ (congrArg (F.homR.app _) (toPseudofunctor_mapId_hom_app_arr x)).trans (F.homR_e _))
    (fun _ _ _ f g x ↦ (congrArg (F.homR.app _) (toPseudofunctor_mapComp_hom_app_arr f g x)).trans
      (F.homR_e _))

/-- The strong transformation `toPseudofunctorMap` applies `homX` to objects. -/
@[simp]
lemma toPseudofunctorMap_app_toFunctor_obj_as {a : LocallyDiscrete Cᵒᵖ}
    (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctorMap.{w'} F).app a).toFunctor.obj x).as = F.homX.app a.as x.as :=
  (rfl)

/-- The strong transformation `toPseudofunctorMap` applies `homR` to arrows. -/
@[simp]
lemma toPseudofunctorMap_app_toFunctor_map_arr {a : LocallyDiscrete Cᵒᵖ}
    {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    (((toPseudofunctorMap.{w'} F).app a).toFunctor.map φ).arr = F.homR.app a.as φ.arr :=
  (rfl)

/-- The naturality isomorphisms of `toPseudofunctorMap` are identity arrows. -/
lemma toPseudofunctorMap_naturality_hom_app_arr {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctorMap F).naturality f).hom.toNatTrans.app x).arr =
      G'.e.app b.as (F.homX.app b.as (((toPseudofunctor.{w'} G).map f).toFunctor.obj x).as) :=
  strongTransMk_naturality_hom_toNatTrans_app_arr _ _ _ _ _ f x

variable (G) in
/-- The strong transformation induced by the identity morphism is the identity. -/
def toPseudofunctorMapId :
    (Hom.id G).toPseudofunctorMap.{w'} ≅ 𝟙 (toPseudofunctor.{w'} G) := by
  refine strongTransIsoMk (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun f x ↦ ?_)
  rw [toPseudofunctorMap_naturality_hom_app_arr]
  simp

/-- The strong transformation induced by a composite is the composite of the induced strong
transformations. -/
def toPseudofunctorMapComp (F' : Hom G' G'') :
    (F.comp F').toPseudofunctorMap.{w'} ≅
      F.toPseudofunctorMap.{w'} ≫ F'.toPseudofunctorMap.{w'} := by
  refine strongTransIsoMk (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun f x ↦ ?_)
  rw [toPseudofunctorMap_naturality_hom_app_arr, StrongTrans.comp_naturality_hom_app]
  refine Eq.symm ((toPseudofunctor_comp_arr_of_left _
    ((toPseudofunctorMap_app_toFunctor_map_arr F' _).trans ((congrArg _
    (toPseudofunctorMap_naturality_hom_app_arr F f x)).trans (F'.homR_e _)))).trans ?_)
  rw [toPseudofunctorMap_naturality_hom_app_arr]
  exact congrArg (fun y ↦ G''.e.app _ (F'.homX.app _ y)) <|
    (toPseudofunctor_map_obj_as f _).trans <|
      (NatTrans.naturality_apply F.homX f.as x.as).symm.trans
        (congrArg _ (toPseudofunctor_map_obj_as f x).symm)

/-- The strong transformation induced by `F` is compatible with the inclusions of the sections of
`X` and `X'`: it restricts to the morphism of discrete pseudofunctors induced by `X ⟶ X'`. -/
def ofObjectsCompToPseudofunctorMapIso :
    ofObjects.{w'} G ≫ F.toPseudofunctorMap ≅ ofPresheafMap F.homX ≫ ofObjects G' := by
  refine strongTransIsoMk (fun _ _ ↦ rfl) (fun a M N φ ↦ ?_) (fun f x ↦ ?_)
  · exact ((congrArg (F.homR.app _) (ofObjectsFunctor_map_arr φ)).trans (F.homR_e _)).trans
      (ofObjectsFunctor_map_arr (G := G')
        (((ofPresheafMap.{w'} F.homX).app a).toFunctor.map φ)).symm
  · rw [ofPresheafMap_comp_ofObjects_naturality_hom_app_arr, StrongTrans.comp_naturality_hom_app]
    refine (toPseudofunctor_comp_arr_of_left _ <| (congrArg (F.homR.app _)
      (ofObjects_naturality_hom_app_arr f x)).trans (F.homR_e _)).trans ?_
    exact (toPseudofunctorMap_naturality_hom_app_arr F f _).trans
      (congrArg (fun y ↦ G'.e.app _ (F.homX.app _ y)) (toPseudofunctor_map_obj_as f _))

/-- The components of the forward morphism of `ofObjectsCompToPseudofunctorMapIso` are identity
arrows. -/
@[simp]
lemma ofObjectsCompToPseudofunctorMapIso_hom_as_app_toNatTrans_app_arr {a : LocallyDiscrete Cᵒᵖ}
    (x : (ofPresheaf.{w'} G.X).obj a) :
    ((F.ofObjectsCompToPseudofunctorMapIso.hom.as.app a).toNatTrans.app x).arr =
      G'.e.app a.as (F.homX.app a.as (ofPresheaf.objEquiv a.as x)) := by
  rw [ofObjectsCompToPseudofunctorMapIso]
  generalize_proofs hobj hmap hnat
  exact strongTransIsoMk_hom_as_app_toNatTrans_app_arr hobj hmap hnat x

/-- The components of the inverse of `ofObjectsCompToPseudofunctorMapIso` are identity arrows. -/
@[simp]
lemma ofObjectsCompToPseudofunctorMapIso_inv_as_app_toNatTrans_app_arr {a : LocallyDiscrete Cᵒᵖ}
    (x : (ofPresheaf.{w'} G.X).obj a) :
    ((F.ofObjectsCompToPseudofunctorMapIso.inv.as.app a).toNatTrans.app x).arr =
      G'.e.app a.as (F.homX.app a.as (ofPresheaf.objEquiv a.as x)) := by
  rw [ofObjectsCompToPseudofunctorMapIso]
  generalize_proofs hobj hmap hnat
  exact strongTransIsoMk_inv_as_app_toNatTrans_app_arr hobj hmap hnat x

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
  -- The naturality isomorphisms of `toPseudofunctorMap F` are identity arrows
  -- (`toPseudofunctorMap_naturality_hom_app_arr`), so the arrow of `h₁` on the left is the image
  -- of `a.hom`, and on the right the restriction of `r'`.
  exact (toPseudofunctor_comp_arr_of_right _ (F.toPseudofunctorMap_naturality_hom_app_arr
    f.op.toLoc _)).symm.trans <| (congrArg Fiber.Hom.arr h₁).trans <|
      (toPseudofunctor_comp_arr_of_left _ (F.toPseudofunctorMap_naturality_hom_app_arr
        f.op.toLoc _)).trans (toPseudofunctor_map_map_arr f.op.toLoc φ)

end Hom

namespace Homotopy

variable {F F' : Hom G G'}

/-- The arrow attached by a homotopy to an object of the groupoid of sections of `G`, as a morphism
of the groupoid of sections of `G'`. -/
def app (η : Homotopy F F') {a : LocallyDiscrete Cᵒᵖ} (x : (toPseudofunctor.{w'} G).obj a) :
    (F.toPseudofunctorMap.app a).toFunctor.obj x ⟶ (F'.toPseudofunctorMap.app a).toFunctor.obj x :=
  ⟨η.hom.app a.as x.as, (η.s_hom _).trans (F.toPseudofunctorMap_app_toFunctor_obj_as x).symm,
    (η.t_hom _).trans (F'.toPseudofunctorMap_app_toFunctor_obj_as x).symm⟩

/-- The arrow underlying `η.app x` is `η x`. -/
@[simp]
lemma app_arr (η : Homotopy F F') {a : LocallyDiscrete Cᵒᵖ} (x : (toPseudofunctor.{w'} G).obj a) :
    (η.app x).arr = η.hom.app a.as x.as :=
  (rfl)

/-- The morphism attached by a homotopy to an object is an isomorphism. -/
instance isIso_app (η : Homotopy F F') {a : LocallyDiscrete Cᵒᵖ}
    (x : (toPseudofunctor.{w'} G).obj a) : IsIso (η.app x) :=
  (isGroupoid_toPseudofunctor_obj G' a).all_isIso _

/-- The arrows attached by a homotopy are natural. -/
@[reassoc]
lemma map_comp_app (η : Homotopy F F') {a : LocallyDiscrete Cᵒᵖ}
    {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    (F.toPseudofunctorMap.app a).toFunctor.map φ ≫ η.app y =
      η.app x ≫ (F'.toPseudofunctorMap.app a).toFunctor.map φ := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨r, hs, ht⟩ := φ
  dsimp only at hs ht
  subst hs ht
  exact Fiber.hom_ext (η.homR_c_hom r)

/-- The naturality square along `f`, at `x`, of a family of arrows from the components of
`F.toPseudofunctorMap` to those of `F'.toPseudofunctorMap`. The naturality isomorphisms `n` and
`n'` of both strong transformations are identity arrows
(`Hom.toPseudofunctorMap_naturality_hom_app_arr`), so the square says that the arrow `β` at the
restriction `x'` of `x` is the restriction of the arrow `α` at `x`. -/
private lemma comp_naturality_eq_iff {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    {x : (toPseudofunctor.{w'} G).obj a} {x' : (toPseudofunctor.{w'} G).obj b}
    (α : (F.toPseudofunctorMap.app a).toFunctor.obj x ⟶
      (F'.toPseudofunctorMap.app a).toFunctor.obj x)
    (β : (F.toPseudofunctorMap.app b).toFunctor.obj x' ⟶
      (F'.toPseudofunctorMap.app b).toFunctor.obj x')
    {n : (F.toPseudofunctorMap.app b).toFunctor.obj x' ⟶
      ((toPseudofunctor.{w'} G').map f).toFunctor.obj
        ((F.toPseudofunctorMap.app a).toFunctor.obj x)}
    {n' : (F'.toPseudofunctorMap.app b).toFunctor.obj x' ⟶
      ((toPseudofunctor.{w'} G').map f).toFunctor.obj
        ((F'.toPseudofunctorMap.app a).toFunctor.obj x)}
    (hn : n.arr = G'.e.app b.as (F.homX.app b.as x'.as))
    (hn' : n'.arr = G'.e.app b.as (F'.homX.app b.as x'.as)) :
    β ≫ n' = n ≫ ((toPseudofunctor.{w'} G').map f).toFunctor.map α ↔
      β.arr = G'.R.map f.as α.arr := by
  have h₁ := toPseudofunctor_comp_arr_of_right β hn'
  have h₂ := (toPseudofunctor_comp_arr_of_left (((toPseudofunctor.{w'} G').map f).toFunctor.map α)
    hn).trans (toPseudofunctor_map_map_arr f α)
  exact ⟨fun h ↦ h₁.symm.trans ((congrArg Fiber.Hom.arr h).trans h₂),
    fun h ↦ Fiber.hom_ext (h₁.trans (h.trans h₂.symm))⟩

/-- The invertible modification between the strong transformations of pseudofunctors induced by a
homotopy: its component at a section `x` of `X` is the arrow `η x`. -/
noncomputable def toPseudofunctorMapIso (η : Homotopy F F') :
    F.toPseudofunctorMap.{w'} ≅ F'.toPseudofunctorMap.{w'} :=
  StrongTrans.isoMk
    (fun _ ↦ Cat.Hom.isoMk (NatIso.ofComponents
      (fun x ↦ @asIso _ _ _ _ (η.app x) (η.isIso_app x)) η.map_comp_app))
    (fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦
      (comp_naturality_eq_iff f (η.app x) (η.app _)
        (F.toPseudofunctorMap_naturality_hom_app_arr f x)
        (F'.toPseudofunctorMap_naturality_hom_app_arr f x)).2 <| by
        rw [app_arr, app_arr, toPseudofunctor_map_obj_as]
        exact NatTrans.naturality_apply η.hom f.as x.as)

/-- The component at `x` of the modification induced by a homotopy `η` is the arrow `η x`. -/
@[simp]
lemma toPseudofunctorMapIso_hom_as_app_toNatTrans_app (η : Homotopy F F')
    {a : LocallyDiscrete Cᵒᵖ} (x : (toPseudofunctor.{w'} G).obj a) :
    (η.toPseudofunctorMapIso.hom.as.app a).toNatTrans.app x = η.app x :=
  (rfl)

/-- The component at `x` of the inverse of the modification induced by a homotopy `η` is the inverse
of the arrow `η x`. -/
@[simp]
lemma toPseudofunctorMapIso_inv_as_app_toNatTrans_app (η : Homotopy F F')
    {a : LocallyDiscrete Cᵒᵖ} (x : (toPseudofunctor.{w'} G).obj a) :
    (η.toPseudofunctorMapIso.inv.as.app a).toNatTrans.app x = inv (η.app x) :=
  (rfl)

/-- The constant homotopy induces the identity modification. -/
@[simp]
lemma toPseudofunctorMapIso_refl (F : Hom G G') :
    (refl F).toPseudofunctorMapIso.{w'} = Iso.refl _ := by
  ext a x
  refine Fiber.hom_ext ?_
  simp only [toPseudofunctorMapIso_hom_as_app_toNatTrans_app, app_arr, refl_hom, NatTrans.comp_app,
    comp_apply, Iso.refl_hom, StrongTrans.homCategory_id_as_app, Cat.Hom.toNatTrans_id,
    NatTrans.id_app, toPseudofunctor_id_arr, Hom.toPseudofunctorMap_app_toFunctor_obj_as]

/-- The inverse homotopy induces the inverse modification. -/
@[simp]
lemma toPseudofunctorMapIso_symm (η : Homotopy F F') :
    η.symm.toPseudofunctorMapIso.{w'} = η.toPseudofunctorMapIso.symm := by
  ext a x
  refine Fiber.hom_ext ?_
  simp only [toPseudofunctorMapIso_hom_as_app_toNatTrans_app, app_arr, symm_hom, NatTrans.comp_app,
    comp_apply, Iso.symm_hom, toPseudofunctorMapIso_inv_as_app_toNatTrans_app,
    toPseudofunctor_inv_arr]

/-- The composite of two homotopies induces the composite of the modifications. -/
@[simp]
lemma toPseudofunctorMapIso_trans {F'' : Hom G G'} (η : Homotopy F F') (θ : Homotopy F' F'') :
    (η.trans θ).toPseudofunctorMapIso.{w'} =
      η.toPseudofunctorMapIso ≪≫ θ.toPseudofunctorMapIso := by
  ext a x
  refine Fiber.hom_ext ?_
  simp only [toPseudofunctorMapIso_hom_as_app_toNatTrans_app, app_arr, trans_hom_app_apply,
    Iso.trans_hom, StrongTrans.homCategory_comp_as_app, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
    toPseudofunctor_comp_arr]

/-- The homotopy given by a modification between the induced strong transformations: it attaches to
a section `x` of `X` the arrow underlying the component of the modification at `x`. -/
def ofToPseudofunctorMapHom (Γ : F.toPseudofunctorMap.{w'} ⟶ F'.toPseudofunctorMap.{w'}) :
    Homotopy F F' where
  hom :=
    { app U := ↾fun x ↦ ((Γ.as.app (.mk U)).toNatTrans.app ⟨x⟩).arr
      naturality U V f := by
        ext x
        have h := (comp_naturality_eq_iff f.toLoc _ _
          ((congrArg Fiber.Hom.arr (StrongTrans.naturalityObjIso_hom _ _ _)).trans
            (F.toPseudofunctorMap_naturality_hom_app_arr _ _))
          ((congrArg Fiber.Hom.arr (StrongTrans.naturalityObjIso_hom _ _ _)).trans
            (F'.toPseudofunctorMap_naturality_hom_app_arr _ _))).1
          (StrongTrans.app_comp_naturalityObjIso_hom Γ f.toLoc ⟨x⟩)
        have hx : ((toPseudofunctor.{w'} G).map f.toLoc).toFunctor.obj ⟨x⟩ = ⟨G.X.map f x⟩ :=
          Fiber.ext (toPseudofunctor_map_obj_as f.toLoc _)
        -- `h` says that the component of `Γ` at the restriction of `x` is the restriction of the
        -- component of `Γ` at `x`
        exact (congrArg (fun z ↦ ((Γ.as.app (.mk V)).toNatTrans.app z).arr) hx.symm).trans h }
  s_hom U x := ((Γ.as.app (.mk U)).toNatTrans.app ⟨x⟩).s_arr.trans
    (F.toPseudofunctorMap_app_toFunctor_obj_as _)
  t_hom U x := ((Γ.as.app (.mk U)).toNatTrans.app ⟨x⟩).t_arr.trans
    (F'.toPseudofunctorMap_app_toFunctor_obj_as _)
  homR_c_hom U r := by
    let φ : (⟨G.s.app U r⟩ : (toPseudofunctor.{w'} G).obj (.mk U)) ⟶ ⟨G.t.app U r⟩ := ⟨r, rfl, rfl⟩
    exact congrArg Fiber.Hom.arr ((Γ.as.app (.mk U)).toNatTrans.naturality φ)

/-- The homotopy given by a modification attaches to `x` the component of the modification. -/
@[simp]
lemma ofToPseudofunctorMapHom_hom_app_apply
    (Γ : F.toPseudofunctorMap.{w'} ⟶ F'.toPseudofunctorMap.{w'}) {U : Cᵒᵖ} (x : G.X.obj U) :
    (ofToPseudofunctorMapHom Γ).hom.app U x = ((Γ.as.app (.mk U)).toNatTrans.app ⟨x⟩).arr :=
  (rfl)

variable (F F') in
/-- **Homotopies are the 2-morphisms.** Homotopies from `F` to `F'` are the same as invertible
modifications between the induced strong transformations of the pseudofunctors of `G` and `G'`. -/
noncomputable def equivToPseudofunctorMapIso :
    Homotopy F F' ≃ (F.toPseudofunctorMap.{w'} ≅ F'.toPseudofunctorMap.{w'}) where
  toFun η := η.toPseudofunctorMapIso
  invFun e := ofToPseudofunctorMapHom e.hom
  left_inv _ := by
    ext U x
    rfl
  right_inv e := by
    ext a x
    exact Fiber.hom_ext rfl

/-- The modification corresponding to a homotopy under `equivToPseudofunctorMapIso`. -/
@[simp]
lemma equivToPseudofunctorMapIso_apply (η : Homotopy F F') :
    equivToPseudofunctorMapIso.{w'} F F' η = η.toPseudofunctorMapIso :=
  (rfl)

/-- The homotopy corresponding to a modification under `equivToPseudofunctorMapIso`. -/
@[simp]
lemma equivToPseudofunctorMapIso_symm_apply
    (e : F.toPseudofunctorMap.{w'} ≅ F'.toPseudofunctorMap.{w'}) :
    (equivToPseudofunctorMapIso F F').symm e = ofToPseudofunctorMapHom e.hom :=
  (rfl)

end Homotopy

namespace Hom

variable (F : Hom G G')

/-- **Restrictions are fully faithful.** The components of the strong transformation induced by `F`
are fully faithful if and only if `G` is the restriction of `G'` along `F`. -/
lemma isRestriction_iff_nonempty_fullyFaithful :
    F.IsRestriction ↔
      ∀ U : C, Nonempty ((F.toPseudofunctorMap.{w'}).app (.mk (op U))).toFunctor.FullyFaithful := by
  rw [isRestriction_iff]
  refine ⟨fun h U ↦ ?_, fun h U x y r' hs ht ↦ ?_⟩
  · choose r hr hu using h (U := op U)
    exact ⟨{
      preimage {x y} φ := ⟨r x.as y.as φ.arr φ.s_arr φ.t_arr, (hr ..).2.1, (hr ..).2.2⟩
      map_preimage φ := Fiber.hom_ext (hr ..).1
      preimage_map φ := Fiber.hom_ext (hu _ _ _ _ _ _ ⟨rfl, φ.s_arr, φ.t_arr⟩).symm }⟩
  · obtain ⟨hF⟩ := h U.unop
    let φ : ((F.toPseudofunctorMap.{w'}).app (.mk U)).toFunctor.obj ⟨x⟩ ⟶
      ((F.toPseudofunctorMap.{w'}).app (.mk U)).toFunctor.obj ⟨y⟩ := ⟨r', hs, ht⟩
    refine ⟨(hF.preimage φ).arr, ⟨congrArg Fiber.Hom.arr (hF.map_preimage φ),
      (hF.preimage φ).s_arr, (hF.preimage φ).t_arr⟩, fun q ⟨h₀, h₁, h₂⟩ ↦ ?_⟩
    let ψ : (⟨x⟩ : (toPseudofunctor.{w'} G).obj (.mk U)) ⟶ ⟨y⟩ := ⟨q, h₁, h₂⟩
    exact congrArg Fiber.Hom.arr (hF.map_injective (f := ψ)
      ((Fiber.hom_ext h₀).trans (hF.map_preimage φ).symm))

/-- **Local equivalences.** A morphism of groupoid objects is a local equivalence if and only if it
is a restriction and the strong transformation it induces is locally essentially surjective. -/
lemma isLocalEquivalence_iff (J : GrothendieckTopology C) :
    F.IsLocalEquivalence J ↔
      F.IsRestriction ∧ (F.toPseudofunctorMap.{w'}).IsLocallyEssSurj J := by
  refine ⟨fun h ↦ ⟨h.isRestriction, ⟨fun {U} y ↦ ?_⟩⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun {U} y ↦ ?_⟩⟩
  · obtain ⟨S, hS, hy⟩ := h.exists_covering y.as
    refine ⟨S, hS, fun V f hf ↦ ?_⟩
    obtain ⟨x, r, hs, ht⟩ := hy f hf
    let φ : ((F.toPseudofunctorMap.{w'}).app (.mk (op V))).toFunctor.obj ⟨x⟩ ⟶
      ((toPseudofunctor.{w'} G').map f.op.toLoc).toFunctor.obj y :=
      ⟨r, hs, ht.trans (toPseudofunctor_map_obj_as f.op.toLoc y).symm⟩
    have : IsIso φ := (isGroupoid_toPseudofunctor_obj G' _).all_isIso _
    exact ⟨⟨x⟩, ⟨asIso φ⟩⟩
  · obtain ⟨S, hS, hy⟩ := h₂.exists_covering_lift (U := U) ⟨y⟩
    refine ⟨S, hS, fun V f hf ↦ ?_⟩
    obtain ⟨x, ⟨e⟩⟩ := hy f hf
    exact ⟨x.as, e.hom.arr, e.hom.s_arr,
      e.hom.t_arr.trans (toPseudofunctor_map_obj_as f.op.toLoc _)⟩

end Hom

end TauCeti.CategoryTheory.GroupoidObject
