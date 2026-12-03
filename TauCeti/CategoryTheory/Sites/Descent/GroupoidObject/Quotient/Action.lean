/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Gerbe
public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.TwoCartesian
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Composition
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj

/-!
# Quotient stacks of actions of representable groups

Let `G` be a group object of a category `C` with finite products and pullbacks, acting on an object
`X`, and let `J` be a subcanonical topology for which `T ↦ (Hom(T, X), Hom(T, G) × Hom(T, X))` is a
prestack. The quotient `CategoryTheory.ModObj.actionQuotient G X J` is defined from the action
itself, with the projection `actionQuotient.π` and the description `actionQuotient.homEquiv` of the
morphisms between the images of points of `X`. This file identifies it with the quotient stack
`TauCeti.Stack.quotient` of the action groupoid of the sheaf of groups represented by `G` acting on
the sheaf represented by `X`.

The comparison is induced by the cocone under the action groupoid given by the projection from `X`
and, for a point `g` of `G` and a point `x` of `X`, by the isomorphism from the image of `x` to the
image of `g • x` corresponding to `g`.

## Main declarations

* `CategoryTheory.ModObj.actionQuotient.πHomEquiv`: the morphisms between the images of two points
  `x y : T ⟶ X` in `[X/G]` are the `g : T ⟶ G` with `g • x = y`, compatibly with composition and
  restriction.
* `TauCeti.Stack.quotient.yonedaActionGroupoid J G X`: the action groupoid of the represented
  sheaves.
* `TauCeti.Stack.quotient.equivalenceActionQuotient J G X`: the equivalence between its quotient
  stack and `CategoryTheory.ModObj.actionQuotient`.
* `TauCeti.Stack.quotient.πCompToActionQuotientIso J G X`: the equivalence is compatible with the
  projections.
* `TauCeti.Stack.quotient.isRelativeGerbe_terminal_lift_of_isTerminal`: if `X` is terminal, the
  quotient stack is a relative gerbe over the terminal pseudofunctor.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
-/

public noncomputable section

universe v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans
open scoped MonObj
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject ModObj

namespace CategoryTheory.ModObj.actionQuotient

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] {T V : C}

/-- The image of a point `x : T ⟶ X` in `[X/G]`. -/
abbrev πObj (x : T ⟶ X) : (actionQuotient G X J).obj (.mk (op T)) :=
  ((π J (G := G)).app (.mk (op T))).toFunctor.obj
    ((ofPresheaf.objEquiv.{max (v + 1) u} (P := yoneda.obj X) (op T)).symm x)

/-- The morphisms between the images of two points `x y : T ⟶ X` in `[X/G]` are the points `g` of
`G` with `g • x = y`. -/
def πHomEquiv (x y : T ⟶ X) :
    (πObj J (G := G) x ⟶ πObj J y) ≃ {g : T ⟶ G // g • x = y} :=
  ((πAppIso J x).homCongr (πAppIso J y)).trans (homEquiv J x y)

/-- On isomorphisms, `πHomEquiv` is `πIsoEquiv`. -/
lemma πHomEquiv_hom (x y : T ⟶ X) (e : πObj J (G := G) x ≅ πObj J y) :
    πHomEquiv J x y e.hom = πIsoEquiv J x y e :=
  (πIsoEquiv_apply J x y e).symm

/-- Composition corresponds to multiplication in the opposite order. -/
@[simp]
lemma πHomEquiv_comp {x y z : T ⟶ X} (φ : πObj J (G := G) x ⟶ πObj J y)
    (ψ : πObj J (G := G) y ⟶ πObj J z) :
    (πHomEquiv J x z (φ ≫ ψ)).val = (πHomEquiv J y z ψ).val * (πHomEquiv J x y φ).val := by
  simp only [πHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, ← homEquiv_comp,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- Identities correspond to the unit. -/
@[simp]
lemma πHomEquiv_id (x : T ⟶ X) : (πHomEquiv J x x (𝟙 (πObj J (G := G) x))).val = 1 := by
  simp only [πHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, Category.id_comp, Iso.inv_hom_id,
    homEquiv_id]

/-- Restriction of morphisms along `f : V ⟶ T` corresponds to composition with `f`. -/
lemma πHomEquiv_map (f : V ⟶ T) {x y : T ⟶ X} (φ : πObj J (G := G) x ⟶ πObj J y)
    (φ' : πObj J (G := G) (f ≫ x) ⟶ πObj J (f ≫ y))
    (h : φ' ≫ (objAppIso (π J (G := G)) f.op.toLoc y).hom =
      (objAppIso (π J (G := G)) f.op.toLoc x).hom ≫
        ((actionQuotient G X J).map f.op.toLoc).toFunctor.map φ) :
    (πHomEquiv J (f ≫ x) (f ≫ y) φ').val = f ≫ (πHomEquiv J x y φ).val := by
  let o : TwoFiberProductFiber J (G := G) (X := X) T :=
    ⟨(discreteObjEquiv T).symm x, (discreteObjEquiv T).symm y, asIso φ⟩
  have hl := twoFiberProductLabel_map J f o
  rw [twoFiberProductLabel_apply, twoFiberProductLabel_apply] at hl
  refine (Eq.trans (congrArg Subtype.val ?_) hl).trans ?_
  · refine Eq.trans ?_ (πHomEquiv_hom J (f ≫ x) (f ≫ y) _)
    refine congrArg _ (((Iso.eq_comp_inv _).2 h).trans ((Category.assoc _ _ _).trans ?_))
    exact (TauCeti.Stack.twoFiberProduct.mapIso_hom _ _ f.op o).symm
  · exact congrArg (f ≫ ·) (congrArg Subtype.val (πHomEquiv_hom J x y (asIso φ))).symm

/-- The lemma `πHomEquiv_map` for points that are equal to the restrictions of `x` and `y`. -/
lemma πHomEquiv_map_of_eq (f : V ⟶ T) {x y : T ⟶ X} {x' y' : V ⟶ X} (hx : x' = f ≫ x)
    (hy : y' = f ≫ y) (φ : πObj J (G := G) x ⟶ πObj J y) (φ' : πObj J (G := G) x' ⟶ πObj J y')
    (h : φ' ≫ objAppMap (π J (G := G)) (a := .mk (op V)) hy ≫
        (objAppIso (π J (G := G)) f.op.toLoc y).hom =
      objAppMap (π J (G := G)) (a := .mk (op V)) hx ≫
        (objAppIso (π J (G := G)) f.op.toLoc x).hom ≫
          ((actionQuotient G X J).map f.op.toLoc).toFunctor.map φ) :
    (πHomEquiv J x' y' φ').val = f ≫ (πHomEquiv J x y φ).val := by
  subst hx hy
  rw [objAppMap_rfl, objAppMap_rfl] at h
  exact πHomEquiv_map J f φ φ' (((congrArg (φ' ≫ ·) (Category.id_comp _)).symm.trans h).trans
    (Category.id_comp _))

end CategoryTheory.ModObj.actionQuotient

namespace TauCeti.Stack.quotient

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  (J : GrothendieckTopology C) [J.Subcanonical] (G : Grp C) (X : C) [ModObj G.X X]

/-- The action groupoid of the sheaf of groups represented by `G` acting on the sheaf represented by
`X`. -/
abbrev yonedaActionGroupoid : GroupoidObject.{v} C :=
  (J.uliftYonedaMulActionSheaf.{v} G X).actionGroupoid

/-- The sheaf of objects of the action groupoid is represented by `X`. -/
def uliftYonedaToYoneda : (yonedaActionGroupoid J G X).X ⟶ yoneda.obj X where
  app T := ↾(GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv G X T)

variable [(actionCategory G.X X).IsPrestack J]

/-- The projection from the sheaf of objects of the action groupoid to `[X/G]`. -/
-- The Hom types in actionHomEquiv_apply and objAppIso_actionHom_hom compute through this
-- composite. Expose it so those component formulas can be stated without equality transports.
@[expose] def actionHom : ofPresheaf.{max (v + 1) u} (yonedaActionGroupoid J G X).X ⟶
    actionQuotient G.X X J :=
  ofPresheafMap (uliftYonedaToYoneda J G X) ≫ actionQuotient.π J

/-- The action projection is induced by the map to the represented sheaf and its projection. -/
lemma actionHom_def : actionHom J G X =
    ofPresheafMap (uliftYonedaToYoneda J G X) ≫ actionQuotient.π J :=
  (rfl)

variable {J G X} {a b : LocallyDiscrete Cᵒᵖ}

/-- The point of `X` given by an object of the action groupoid. -/
abbrev toPoint (x : (yonedaActionGroupoid J G X).X.obj a.as) : a.as.unop ⟶ X :=
  (uliftYonedaToYoneda J G X).app a.as x

/-- The morphisms between the images of two objects `x` and `y` of the action groupoid in `[X/G]`
are the sections `g` of the sheaf of groups with `g • x = y`. -/
def actionHomEquiv (x y : (yonedaActionGroupoid J G X).X.obj a.as) :
    (objApp (actionHom J G X) x ⟶ objApp (actionHom J G X) y) ≃
      {g : (J.uliftYonedaGrp.{v}.obj G).obj.obj a.as // g • x = y} :=
  (actionQuotient.πHomEquiv J (T := a.as.unop) (toPoint x) (toPoint y)).trans
    ((GrothendieckTopology.uliftYonedaGrpObjEquiv G a.as).symm.toEquiv.subtypeEquiv (fun g ↦ by
      rw [← (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv G X a.as).injective.eq_iff]
      rw [GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv_smul]
      simp [toPoint, uliftYonedaToYoneda]))

/-- The equivalence `actionHomEquiv` in terms of `actionQuotient.πHomEquiv`. -/
lemma actionHomEquiv_apply {x y : (yonedaActionGroupoid J G X).X.obj a.as}
    (φ : objApp (actionHom J G X) x ⟶ objApp (actionHom J G X) y) :
    (actionHomEquiv x y φ).val = (GrothendieckTopology.uliftYonedaGrpObjEquiv G a.as).symm
      (actionQuotient.πHomEquiv J (T := a.as.unop) (toPoint x) (toPoint y) φ).val :=
  (rfl)

/-- Composition corresponds to multiplication in the opposite order. -/
lemma actionHomEquiv_comp {x y z : (yonedaActionGroupoid J G X).X.obj a.as}
    (φ : objApp (actionHom J G X) x ⟶ objApp (actionHom J G X) y)
    (ψ : objApp (actionHom J G X) y ⟶ objApp (actionHom J G X) z) :
    (actionHomEquiv x z (φ ≫ ψ)).val = (actionHomEquiv y z ψ).val * (actionHomEquiv x y φ).val := by
  rw [actionHomEquiv_apply, actionHomEquiv_apply, actionHomEquiv_apply, ← map_mul]
  exact congrArg _ (actionQuotient.πHomEquiv_comp J (T := a.as.unop) (x := toPoint x)
    (y := toPoint y) (z := toPoint z) φ ψ)

/-- The identifications at equal sections correspond to the unit. -/
lemma actionHomEquiv_objAppMap {x y : (yonedaActionGroupoid J G X).X.obj a.as} (h : x = y) :
    (actionHomEquiv x y (objAppMap (actionHom J G X) h)).val = 1 := by
  subst h
  rw [objAppMap_rfl, actionHomEquiv_apply, ← map_one
    (GrothendieckTopology.uliftYonedaGrpObjEquiv (J := J) G a.as).symm]
  exact congrArg _ (actionQuotient.πHomEquiv_id J (T := a.as.unop) (toPoint x))

/-- The comparison of `actionHom` with restriction, in terms of that of `actionQuotient.π`. -/
lemma objAppIso_actionHom_hom (f : a ⟶ b) (x : (yonedaActionGroupoid J G X).X.obj a.as) :
    (objAppIso (actionHom J G X) f x).hom = objAppMap (actionQuotient.π J (G := G.X))
      (NatTrans.naturality_apply (uliftYonedaToYoneda J G X) f.as x) ≫
      (objAppIso (actionQuotient.π J (G := G.X)) f (toPoint x)).hom :=
  objAppIso_ofPresheafMap_comp_hom _ _ f x

/-- Restriction of morphisms corresponds to restriction of sections of the sheaf of groups. -/
lemma actionHomEquiv_map (f : a ⟶ b) {x y : (yonedaActionGroupoid J G X).X.obj a.as}
    (φ : objApp (actionHom J G X) x ⟶ objApp (actionHom J G X) y)
    (φ' : objApp (actionHom J G X) ((yonedaActionGroupoid J G X).X.map f.as x) ⟶
      objApp (actionHom J G X) ((yonedaActionGroupoid J G X).X.map f.as y))
    (h : φ' ≫ (objAppIso (actionHom J G X) f y).hom =
      (objAppIso (actionHom J G X) f x).hom ≫
        ((actionQuotient G.X X J).map f).toFunctor.map φ) :
    (actionHomEquiv _ _ φ').val =
      (J.uliftYonedaGrp.{v}.obj G).obj.map f.as (actionHomEquiv x y φ).val := by
  apply (GrothendieckTopology.uliftYonedaGrpObjEquiv G b.as).injective
  rw [GrothendieckTopology.uliftYonedaGrpObjEquiv_map, actionHomEquiv_apply, actionHomEquiv_apply,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  refine actionQuotient.πHomEquiv_map_of_eq J f.as.unop (x := toPoint x) (y := toPoint y)
    (NatTrans.naturality_apply (uliftYonedaToYoneda J G X) f.as x)
    (NatTrans.naturality_apply (uliftYonedaToYoneda J G X) f.as y) φ φ' ?_
  rw [objAppIso_actionHom_hom, objAppIso_actionHom_hom] at h
  exact h.trans (Category.assoc _ _ _)

/-- The isomorphism from the image of `x` to the image of `g • x` in `[X/G]` given by an arrow
`(g, x)` of the action groupoid. -/
def actionCell (r : (yonedaActionGroupoid J G X).R.obj a.as) :
    objApp (actionHom J G X) ((yonedaActionGroupoid J G X).s.app a.as r) ≅
      objApp (actionHom J G X) ((yonedaActionGroupoid J G X).t.app a.as r) :=
  asIso ((actionHomEquiv _ _).symm ⟨r.1, rfl⟩)

/-- The isomorphism `actionCell (g, x)` corresponds to `g`. -/
lemma actionHomEquiv_actionCell_hom (r : (yonedaActionGroupoid J G X).R.obj a.as) :
    (actionHomEquiv _ _ (actionCell r).hom).val = r.1 :=
  congrArg Subtype.val ((actionHomEquiv _ _).apply_symm_apply _)

/-- Morphisms between images are equal if the corresponding sections of the sheaf of groups are. -/
lemma actionHomEquiv_ext {x y : (yonedaActionGroupoid J G X).X.obj a.as}
    {φ ψ : objApp (actionHom J G X) x ⟶ objApp (actionHom J G X) y}
    (h : (actionHomEquiv x y φ).val = (actionHomEquiv x y ψ).val) : φ = ψ :=
  (actionHomEquiv x y).injective (Subtype.ext h)

/-- The isomorphisms `actionCell` are compatible with restriction. -/
lemma actionCell_map (f : a ⟶ b) (r : (yonedaActionGroupoid J G X).R.obj a.as) :
    (actionCell (a := b) ((yonedaActionGroupoid J G X).R.map f.as r)).hom ≫
        objAppMap (actionHom J G X)
          (NatTrans.naturality_apply (yonedaActionGroupoid J G X).t f.as r) ≫
          (objAppIso (actionHom J G X) f ((yonedaActionGroupoid J G X).t.app a.as r)).hom =
      objAppMap (actionHom J G X)
          (NatTrans.naturality_apply (yonedaActionGroupoid J G X).s f.as r) ≫
        (objAppIso (actionHom J G X) f ((yonedaActionGroupoid J G X).s.app a.as r)).hom ≫
          ((actionQuotient G.X X J).map f).toFunctor.map (actionCell r).hom := by
  let φ := (objAppIso (actionHom J G X) f ((yonedaActionGroupoid J G X).s.app a.as r)).hom ≫
    ((actionQuotient G.X X J).map f).toFunctor.map (actionCell r).hom ≫
      (objAppIso (actionHom J G X) f ((yonedaActionGroupoid J G X).t.app a.as r)).inv
  have hφ := actionHomEquiv_map f (actionCell r).hom φ (by simp [φ])
  have key : (actionCell (a := b) ((yonedaActionGroupoid J G X).R.map f.as r)).hom ≫
      objAppMap (actionHom J G X)
        (NatTrans.naturality_apply (yonedaActionGroupoid J G X).t f.as r) =
      objAppMap (actionHom J G X)
        (NatTrans.naturality_apply (yonedaActionGroupoid J G X).s f.as r) ≫ φ := by
    apply actionHomEquiv_ext
    rw [actionHomEquiv_comp, actionHomEquiv_comp, actionHomEquiv_objAppMap,
      actionHomEquiv_objAppMap, hφ, actionHomEquiv_actionCell_hom, actionHomEquiv_actionCell_hom,
      one_mul, mul_one]
    rfl
  rw [reassoc_of% key]
  simp [φ]

/-- The isomorphism `actionCell (g, x)` still corresponds to `g` after composition with
identifications at equal sections. -/
lemma actionHomEquiv_objAppMap_comp_actionCell_hom_comp
    (r : (yonedaActionGroupoid J G X).R.obj a.as) {x y : (yonedaActionGroupoid J G X).X.obj a.as}
    (hs : x = (yonedaActionGroupoid J G X).s.app a.as r)
    (ht : (yonedaActionGroupoid J G X).t.app a.as r = y) :
    (actionHomEquiv x y (objAppMap (actionHom J G X) hs ≫ (actionCell r).hom ≫
      objAppMap (actionHom J G X) ht)).val = r.1 := by
  rw [actionHomEquiv_comp, actionHomEquiv_comp, actionHomEquiv_objAppMap,
    actionHomEquiv_objAppMap, actionHomEquiv_actionCell_hom, one_mul, mul_one]

variable (J G X) in
/-- The cocone under the action groupoid with values in `[X/G]`: the projection from `X` with the
isomorphisms `actionCell`. -/
@[expose] def actionCocone :
    Cocone.{max (v + 1) u} (yonedaActionGroupoid J G X) (actionQuotient G.X X J) where
  hom := actionHom J G X
  iso := isoOfCells _ (fun _ r ↦ actionCell r) (fun _ _ f r ↦ actionCell_map f r)
  cellApp_c r r' h := by
    apply actionHomEquiv_ext
    rw [arrowApp_eq, cellApp_isoOfCells_hom, cellApp_isoOfCells_hom, cellApp_isoOfCells_hom,
      actionHomEquiv_objAppMap_comp_actionCell_hom_comp, actionHomEquiv_comp, actionHomEquiv_comp,
      actionHomEquiv_objAppMap, actionHomEquiv_actionCell_hom, actionHomEquiv_actionCell_hom,
      mul_one]

/-- The cocone `actionCocone` sends a morphism of the action groupoid to the morphism of `[X/G]`
that corresponds to the same section of the sheaf of groups. -/
lemma actionHomEquiv_actionCocone_map
    {x y : (toPseudofunctor.{max (v + 1) u} (yonedaActionGroupoid J G X)).obj a} (φ : x ⟶ y) :
    actionHomEquiv x.as y.as ((actionCocone J G X).map φ) =
      Sheaf.MulActionSheaf.actionGroupoid.homEquiv (U := a.as) x y φ := by
  refine Subtype.ext (Eq.trans ?_ (Sheaf.MulActionSheaf.actionGroupoid.homEquiv_apply_coe
    (U := a.as) φ).symm)
  have h : (actionCocone J G X).map φ = objAppMap (actionHom J G X) φ.s_arr.symm ≫
      (actionCell φ.arr).hom ≫ objAppMap (actionHom J G X) φ.t_arr :=
    ((actionCocone J G X).map_def φ).trans <| (arrowApp_eq _ _ _ _).trans <|
      congrArg (fun t ↦ _ ≫ t ≫ _) (cellApp_isoOfCells_hom _ _ _ φ.arr)
  exact (congrArg (fun t ↦ (actionHomEquiv x.as y.as t).val) h).trans
    (actionHomEquiv_objAppMap_comp_actionCell_hom_comp φ.arr φ.s_arr.symm φ.t_arr)

/-- The strong transformation from the prestack of the action groupoid to `[X/G]` is fully faithful
on fibres. -/
def fullyFaithfulActionCoconeToStrongTransApp (a : LocallyDiscrete Cᵒᵖ) :
    ((actionCocone J G X).toStrongTrans.app a).toFunctor.FullyFaithful where
  preimage {x y} φ := (Sheaf.MulActionSheaf.actionGroupoid.homEquiv (U := a.as) x y).symm
    (actionHomEquiv x.as y.as φ)
  map_preimage {x y} _ := (actionHomEquiv x.as y.as).injective
    ((actionHomEquiv_actionCocone_map _).trans (Equiv.apply_symm_apply _ _))
  preimage_map φ := (Equiv.symm_apply_eq _).2 (actionHomEquiv_actionCocone_map φ)

/-- Every object of `[X/G]` comes locally from a point of `X`, so the strong transformation from the
prestack of the action groupoid is locally essentially surjective. -/
instance isLocallyEssSurj_actionCocone : (actionCocone J G X).toStrongTrans.IsLocallyEssSurj J where
  exists_covering_lift {U} y := by
    obtain ⟨R, hR, h⟩ := (actionQuotient.isLocallyEssSurj_π J (G := G.X)).exists_covering_lift y
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨x, ⟨e⟩⟩ := h f hf
    let x' := (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv (J := J) G X (op V)).symm
      (ofPresheaf.objEquiv (op V) x)
    have hx' : (ofPresheaf.objEquiv (op V)).symm (toPoint (a := .mk (op V)) x') = x :=
      (Equiv.symm_apply_eq _).2 (Equiv.apply_symm_apply _ _)
    exact ⟨⟨x'⟩, ⟨eqToIso (congrArg
      ((actionQuotient.π J (G := G.X) (X := X)).app (.mk (op V))).toFunctor.obj hx') ≪≫ e⟩⟩

section

variable [(actionQuotient G.X X J).IsStack J]

variable (J G X) in
/-- The comparison from the quotient stack of the action groupoid to `actionQuotient`. -/
def toActionQuotient : quotient J (yonedaActionGroupoid J G X) ⟶ actionQuotient G.X X J :=
  desc J (actionCocone J G X).toStrongTrans

variable (J G X) in
/-- The comparison with `actionQuotient` is compatible with the projections. -/
def πCompToActionQuotientIso : π J (yonedaActionGroupoid J G X) ≫ toActionQuotient J G X ≅
    ofPresheafMap (uliftYonedaToYoneda J G X) ≫ actionQuotient.π J :=
  πCompDescIso J (actionCocone J G X)

variable [(quotient J (yonedaActionGroupoid J G X)).IsStack J]

/-- The comparison with `actionQuotient` is an equivalence on fibres. -/
instance isEquivalence_toActionQuotient_app (a : LocallyDiscrete Cᵒᵖ) :
    ((toActionQuotient J G X).app a).toFunctor.IsEquivalence :=
  isEquivalence_desc_app J _ (fun U ↦ fullyFaithfulActionCoconeToStrongTransApp (.mk (op U)))
    a.as.unop

variable (J G X) in
/-- **The quotient stack of an action of a representable group**: the quotient stack of the action
groupoid is equivalent to `CategoryTheory.ModObj.actionQuotient`. -/
def equivalenceActionQuotient :
    Bicategory.Equivalence (quotient J (yonedaActionGroupoid J G X)) (actionQuotient G.X X J) :=
  (toActionQuotient J G X).equivalenceOfIsEquivalence

/-- If `X` is terminal, then `[X/G]` is a relative gerbe over the terminal pseudofunctor, because
its comparison with `CategoryTheory.ModObj.actionQuotient` is an equivalence and the latter is a
relative gerbe (`CategoryTheory.ModObj.actionQuotient.isRelativeGerbe_terminal_lift`). -/
theorem isRelativeGerbe_terminal_lift_of_isTerminal (hX : IsTerminal X) :
    (terminal.lift (quotient J (yonedaActionGroupoid J G X))).IsRelativeGerbe J :=
  have : (toActionQuotient J G X).IsRelativeGerbe J :=
    StrongTrans.isRelativeGerbe_of_isEquivalence _ fun _ ↦ inferInstance
  have := actionQuotient.isRelativeGerbe_terminal_lift G.X X J hX
  have : (toActionQuotient J G X ≫ terminal.lift (actionQuotient G.X X J)).IsRelativeGerbe J :=
    StrongTrans.isRelativeGerbe_comp _ _
  StrongTrans.isRelativeGerbe_of_iso
    (α := toActionQuotient J G X ≫ terminal.lift (actionQuotient G.X X J))
    ⟨terminal.homMk _ _, terminal.homMk _ _, terminal.hom_ext _ _ _ _, terminal.hom_ext _ _ _ _⟩

end

end TauCeti.Stack.quotient
