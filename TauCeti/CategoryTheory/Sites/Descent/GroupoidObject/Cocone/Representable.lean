/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Representable

import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Descent data for a representable groupoid

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on a category `C`, and
suppose that `X` and `R` are represented by objects `U` and `V` of `C`. The source and the target
are then morphisms `s t : V ⟶ U`, and composition is a law on the pairs of morphisms
`f g : T ⟶ V` with `t ∘ f = s ∘ g`
(`TauCeti.CategoryTheory.Sites.GroupoidObject.Representable`). For a pseudofunctor
`H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`, a *descent datum* for `G` with values in `H` is an object `M` of
`H(U)` with an isomorphism `φ : s^* M ≅ t^* M` in `H(V)` that satisfies the cocycle condition
`(c f g)^* φ = f^* φ ≫ g^* φ` for all composable `f g : T ⟶ V`. For schemes and quasi-coherent
modules these are the quasi-coherent modules on the groupoid scheme `(U, V, s, t, c)`.

The cocones under `G` with values in `H`
(`TauCeti.CategoryTheory.GroupoidObject.Cocone`) are described in terms of all sections of `X` and
`R`. This file proves that evaluation at the universal sections is an equivalence from the category
of cocones to the category of descent data.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.DescentDatum`: the category of descent data.
* `TauCeti.CategoryTheory.GroupoidObject.Cocone.toDescentDatum`: evaluation of cocones at the
  universal sections, an equivalence of categories by
  `TauCeti.CategoryTheory.GroupoidObject.Cocone.isEquivalence_toDescentDatum`. On the cocone of a
  strong transformation its underlying object is the value at the universal object
  (`Cocone.ofStrongTransFunctor_comp_toDescentDatum_comp_forget`).

## References

* [Stacks Project, Lemma 78.23.2](https://stacks.math.columbia.edu/tag/044U)
-/

public section

universe w' w v' u' v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open Pseudofunctor.StrongTrans Pseudofunctor.LocallyDiscreteOpToCat
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C]

section DescentDatum

variable {G : GroupoidObject.{w} C} {U V : C}
  (hX : G.X.RepresentableBy U) (hR : G.R.RepresentableBy V)

/-- **Descent data for a representable groupoid**: an object `M` of the fibre `H(U)` over the object
representing the presheaf of objects of `G`, with an isomorphism `φ : s^* M ≅ t^* M` over the object
representing the presheaf of arrows, such that `(c f g)^* φ = f^* φ ≫ g^* φ` for all composable
`f g : T ⟶ V`. -/
structure DescentDatum (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) where
  /-- The underlying object. -/
  obj : H.obj (.mk (op U))
  /-- The isomorphism between the pullbacks along the source and the target. -/
  iso : (H.map (sourceHom hX hR).op.toLoc).toFunctor.obj obj ≅
    (H.map (targetHom hX hR).op.toLoc).toFunctor.obj obj
  /-- The cocycle condition. -/
  pullHom_compHom ⦃T : C⦄ (f g : T ⟶ V) (h : f ≫ targetHom hX hR = g ≫ sourceHom hX hR) :
    pullHom iso.hom (compHom hX hR f g h) (f ≫ sourceHom hX hR) (g ≫ targetHom hX hR)
        (compHom_sourceHom hX hR f g h) (compHom_targetHom hX hR f g h) =
      pullHom iso.hom f (f ≫ sourceHom hX hR) (f ≫ targetHom hX hR) rfl rfl ≫
        pullHom iso.hom g (f ≫ targetHom hX hR) (g ≫ targetHom hX hR) h.symm rfl

namespace DescentDatum

variable {hX hR} {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- A morphism of descent data: a morphism of the underlying objects compatible with the
isomorphisms. -/
@[ext]
structure Hom (D D' : DescentDatum hX hR H) where
  /-- The morphism of the underlying objects. -/
  hom : D.obj ⟶ D'.obj
  /-- The morphism is compatible with the isomorphisms. -/
  comm : D.iso.hom ≫ (H.map (targetHom hX hR).op.toLoc).toFunctor.map hom =
    (H.map (sourceHom hX hR).op.toLoc).toFunctor.map hom ≫ D'.iso.hom

attribute [reassoc] Hom.comm

/-- Descent data for a representable groupoid form a category. -/
@[simps]
instance category : Category (DescentDatum hX hR H) where
  Hom := Hom
  id D := { hom := 𝟙 _, comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := by rw [Functor.map_comp, Functor.map_comp, f.comm_assoc, g.comm, Category.assoc] }

/-- Morphisms of descent data are determined by the morphisms of the underlying objects. -/
@[ext]
lemma hom_ext {D D' : DescentDatum hX hR H} {f g : D ⟶ D'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Isomorphisms of descent data are the isomorphisms of the underlying objects compatible with the
isomorphisms between the pullbacks. -/
@[expose, simps]
def isoMk {D D' : DescentDatum hX hR H} (e : D.obj ≅ D'.obj)
    (comm : D.iso.hom ≫ (H.map (targetHom hX hR).op.toLoc).toFunctor.map e.hom =
      (H.map (sourceHom hX hR).op.toLoc).toFunctor.map e.hom ≫ D'.iso.hom) : D ≅ D' where
  hom := ⟨e.hom, comm⟩
  inv := ⟨e.inv, (CommSq.vert_inv (g := (H.map (sourceHom hX hR).op.toLoc).toFunctor.mapIso e)
    (h := (H.map (targetHom hX hR).op.toLoc).toFunctor.mapIso e) ⟨comm⟩).w⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

variable (hX hR H) in
/-- The functor sending a descent datum to its underlying object. -/
@[expose, simps]
def forget : DescentDatum hX hR H ⥤ H.obj (.mk (op U)) where
  obj D := D.obj
  map f := f.hom

/-- The functor to the underlying objects is faithful. -/
instance faithful_forget : (forget hX hR H).Faithful where
  map_injective h := hom_ext h

end DescentDatum

end DescentDatum

variable {G : GroupoidObject.{v} C} {U V : C}
  (hX : G.X.RepresentableBy U) (hR : G.R.RepresentableBy V)

section OfCells

-- The binders of this section are variables, so that their universe levels are determined before
-- the statements are elaborated.
variable {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w'}} {h : ofPresheaf.{w'} G.X ⟶ H}
  (β : ofPresheafMap.{w'} G.s ≫ h ≅ ofPresheafMap.{w'} G.t ≫ h)

/-- The isomorphism `s^* M ≅ t^* M` given by an invertible modification `β : h ∘ s ≅ h ∘ t`, for the
value `M` of `h` at the universal object of `G`: the component of `β` at the universal arrow. -/
noncomputable def descentIso :
    (H.map (sourceHom hX hR).op.toLoc).toFunctor.obj
        (objApp h (a := .mk (op U)) (hX.homEquiv (𝟙 U))) ≅
      (H.map (targetHom hX hR).op.toLoc).toFunctor.obj
        (objApp h (a := .mk (op U)) (hX.homEquiv (𝟙 U))) :=
  (hX.objAppIso h (sourceHom hX hR)).symm ≪≫
    asIso (arrowApp β.hom (a := .mk (op V)) (hR.homEquiv (𝟙 V)) (homEquiv_sourceHom hX hR).symm
      (homEquiv_targetHom hX hR).symm) ≪≫ hX.objAppIso h (targetHom hX hR)

/-- The definition of `descentIso`, whose body is not exposed. -/
lemma descentIso_hom :
    (descentIso hX hR β).hom = (hX.objAppIso h (sourceHom hX hR)).inv ≫
      arrowApp β.hom (a := .mk (op V)) (hR.homEquiv (𝟙 V)) (homEquiv_sourceHom hX hR).symm
        (homEquiv_targetHom hX hR).symm ≫ (hX.objAppIso h (targetHom hX hR)).hom :=
  (rfl)

/-- The pullback of `descentIso` along `f : T ⟶ V` is the component of the modification at the arrow
classified by `f`. -/
lemma pullHom_descentIso {T : C}
    (f : T ⟶ V) (x y : T ⟶ U) (hx : f ≫ sourceHom hX hR = x) (hy : f ≫ targetHom hX hR = y)
    (hx' : G.s.app _ (hR.homEquiv f) = hX.homEquiv x)
    (hy' : G.t.app _ (hR.homEquiv f) = hX.homEquiv y) :
    pullHom (descentIso hX hR β).hom f x y hx hy =
      (hX.objAppIso h x).inv ≫ arrowApp β.hom (a := .mk (op T)) (hR.homEquiv f) hx' hy' ≫
        (hX.objAppIso h y).hom := by
  have aux {D : Type _} [Category D] {X X₁ S T Y₁ Y : D} (a : X ≅ X₁) (b : X₁ ≅ S) {φ : S ⟶ T}
      (d : Y₁ ≅ T) (e : Y ≅ Y₁) {k : X ⟶ Y} (w : (a.hom ≫ b.hom) ≫ φ = k ≫ e.hom ≫ d.hom) :
      b.hom ≫ φ ≫ d.inv = a.inv ≫ k ≫ e.hom := by
    rw [Iso.eq_inv_comp, ← cancel_mono d.hom]
    simpa using w
  have ps : hR.homEquiv f = G.R.map f.op.toLoc.as (hR.homEquiv (𝟙 V)) := hR.homEquiv_eq f
  have ls : (sourceHom hX hR).op.toLoc ≫ f.op.toLoc = x.op.toLoc := by rw [← hx]; rfl
  have lt : (targetHom hX hR).op.toLoc ≫ f.op.toLoc = y.op.toLoc := by rw [← hy]; rfl
  have qs : hX.homEquiv x = G.X.map f.op.toLoc.as (hX.homEquiv (sourceHom hX hR)) := by
    rw [← hx]
    exact hX.homEquiv_comp f _
  have qt : hX.homEquiv y = G.X.map f.op.toLoc.as (hX.homEquiv (targetHom hX hR)) := by
    rw [← hy]
    exact hX.homEquiv_comp f _
  refine aux (hX.objAppIso h x) ((Cat.Hom.toNatIso (H.mapComp' _ _ _ ls)).app _)
    ((Cat.Hom.toNatIso (H.mapComp' _ _ _ lt)).app _) (hX.objAppIso h y) ?_
  -- `erw`: the components of the natural isomorphisms agree with those in the two rewriting lemmas
  -- only up to unfolding.
  erw [hX.objAppIso_hom_comp_mapComp' h (sourceHom hX hR) f x ls qs,
    hX.objAppIso_hom_comp_mapComp' h (targetHom hX hR) f y lt qt]
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, descentIso_hom, Iso.hom_inv_id_assoc,
    Functor.map_comp, ← reassoc_of% (arrowApp_map β.hom f.op.toLoc (hR.homEquiv (𝟙 V))
      (homEquiv_sourceHom hX hR).symm (homEquiv_targetHom hX hR).symm),
    objAppMap_comp_arrowApp_assoc, arrowApp_comp_objAppMap_assoc]
  exact congrArg (· ≫ _) (arrowApp_congr β.hom ps.symm _ _)

/-- The isomorphism `descentIso β` satisfies the cocycle condition at the composable morphisms
`f g : T ⟶ V` if and only if `β` sends the composite of the arrows which they classify to the
composite of their images. -/
lemma pullHom_compHom_descentIso_iff {T : C} (f g : T ⟶ V)
    (hfg : f ≫ targetHom hX hR = g ≫ sourceHom hX hR)
    (hfg' : G.t.app _ (hR.homEquiv f) = G.s.app _ (hR.homEquiv g)) :
    pullHom (descentIso hX hR β).hom (compHom hX hR f g hfg) (f ≫ sourceHom hX hR)
          (g ≫ targetHom hX hR) (compHom_sourceHom hX hR f g hfg)
          (compHom_targetHom hX hR f g hfg) =
        pullHom (descentIso hX hR β).hom f (f ≫ sourceHom hX hR) (f ≫ targetHom hX hR) rfl rfl ≫
          pullHom (descentIso hX hR β).hom g (f ≫ targetHom hX hR) (g ≫ targetHom hX hR)
            hfg.symm rfl ↔
      arrowApp β.hom (a := .mk (op T)) (G.c (hR.homEquiv f) (hR.homEquiv g) hfg') (G.s_c _ _ _)
          (G.t_c _ _ _) =
        cellApp β.hom (a := .mk (op T)) (hR.homEquiv f) ≫ objAppMap h hfg' ≫
          cellApp β.hom (a := .mk (op T)) (hR.homEquiv g) := by
  have hs := homEquiv_comp_sourceHom hX hR f
  have ht := homEquiv_comp_targetHom hX hR f
  have ht' := homEquiv_comp_targetHom hX hR g
  have hs' := (congrArg hX.homEquiv hfg).trans (homEquiv_comp_sourceHom hX hR g)
  have hc := homEquiv_compHom hX hR f g hfg
  rw [pullHom_descentIso hX hR β (compHom hX hR f g hfg) _ _ _ _
      ((congrArg _ hc).trans ((G.s_c _ _ _).trans hs.symm))
      ((congrArg _ hc).trans ((G.t_c _ _ _).trans ht'.symm)),
    pullHom_descentIso hX hR β f _ _ _ _ hs.symm ht.symm,
    pullHom_descentIso hX hR β g _ _ _ _ hs'.symm ht'.symm]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.cancel_iso_inv_left]
  rw [← Category.assoc, ← Category.assoc, cancel_mono, arrowApp_congr β.hom hc]
  rw [← cancel_epi (objAppMap h (a := .mk (op T)) hs),
    ← cancel_mono (objAppMap h (a := .mk (op T)) ht')]
  simp only [Category.assoc, objAppMap_comp_arrowApp, arrowApp_comp_objAppMap]
  rw [arrowApp_def β.hom (hR.homEquiv f), arrowApp_def β.hom (hR.homEquiv g)]
  simp

variable {h' : ofPresheaf.{w'} G.X ⟶ H}
  (β' : ofPresheafMap.{w'} G.s ≫ h' ≅ ofPresheafMap.{w'} G.t ≫ h') (M : h ⟶ h')

include hR in
/-- A modification compatible with two invertible modifications at the universal arrow is
compatible with them at every arrow. -/
lemma cellApp_comp_modApp_of_universal
    (hM : cellApp β.hom (a := .mk (op V)) (hR.homEquiv (𝟙 V)) ≫
        modApp M (a := .mk (op V)) (G.t.app _ (hR.homEquiv (𝟙 V))) =
      modApp M (a := .mk (op V)) (G.s.app _ (hR.homEquiv (𝟙 V))) ≫
        cellApp β'.hom (a := .mk (op V)) (hR.homEquiv (𝟙 V)))
    {a : LocallyDiscrete Cᵒᵖ} (r : G.R.obj a.as) :
    cellApp β.hom r ≫ modApp M (G.t.app a.as r) =
      modApp M (G.s.app a.as r) ≫ cellApp β'.hom r := by
  have := isEquivalence_sectionEvaluation.{w'} H hR
  let m₁ := β.hom ≫ _ ◁ M
  let m₂ := _ ◁ M ≫ β'.hom
  -- The components of `m₁` and `m₂`. After `cellApp_def` both sides agree by definition: `modApp`
  -- of a vertical composite and of a whiskering unfolds by `homCategory_comp_as_app`,
  -- `whiskerLeft_as_app`, `Cat.Hom₂.comp_app` and `Cat.whiskerLeft_app`. These lemmas cannot be
  -- used with `rw`, since the components of `ofPresheafMap G.t ≫ h` are composites in `Cat` only
  -- after unfolding, so the goal is not type-correct for `rw` after the first two of them.
  have hm₁ {b : LocallyDiscrete Cᵒᵖ} (r : G.R.obj b.as) :
      modApp m₁ r = cellApp β.hom r ≫ modApp M (G.t.app b.as r) := by
    rw [cellApp_def]
    rfl
  have hm₂ {b : LocallyDiscrete Cᵒᵖ} (r : G.R.obj b.as) :
      modApp m₂ r = modApp M (G.s.app b.as r) ≫ cellApp β'.hom r := by
    rw [cellApp_def]
    rfl
  -- The two modifications agree at the universal arrow, hence at every arrow.
  have key : m₁ = m₂ :=
    (sectionEvaluation.{w'} H (a := .mk (op V)) (hR.homEquiv (𝟙 V))).map_injective
      ((hm₁ _).trans (hM.trans (hm₂ _).symm))
  rw [← hm₁, ← hm₂, key]

end OfCells

namespace Cocone

variable {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w'}}

/-- **The descent datum of a cocone**: the value of the cocone at the universal object of `G`, with
the component of its invertible modification at the universal arrow. -/
-- The body is exposed because the statement of `toDescentDatumObj_iso` depends on it: the two sides
-- have the same type only by `toDescentDatumObj_obj`.
@[expose, simps]
noncomputable def toDescentDatumObj (c : Cocone.{w'} G H) : DescentDatum hX hR H where
  obj := objApp c.hom (a := .mk (op U)) (hX.homEquiv (𝟙 U))
  iso := descentIso hX hR c.iso
  pullHom_compHom _ f g hfg := (pullHom_compHom_descentIso_iff hX hR c.iso f g hfg
    ((comp_targetHom_eq_comp_sourceHom_iff hX hR f g).1 hfg)).2 (c.cellApp_c _ _ _)

section Hom

variable {c c' : Cocone.{w'} G H} (M : c.hom ⟶ c'.hom)

/-- A modification is compatible with the isomorphisms of the descent data of two cocones if and
only if it is compatible with their components at the universal arrow. -/
lemma descentIso_comp_map_modApp_iff :
    (descentIso hX hR c.iso).hom ≫ (H.map (targetHom hX hR).op.toLoc).toFunctor.map
          (modApp M (a := .mk (op U)) (hX.homEquiv (𝟙 U))) =
        (H.map (sourceHom hX hR).op.toLoc).toFunctor.map
          (modApp M (a := .mk (op U)) (hX.homEquiv (𝟙 U))) ≫ (descentIso hX hR c'.iso).hom ↔
      cellApp c.iso.hom (a := .mk (op V)) (hR.homEquiv (𝟙 V)) ≫
          modApp M (a := .mk (op V)) (G.t.app _ (hR.homEquiv (𝟙 V))) =
        modApp M (a := .mk (op V)) (G.s.app _ (hR.homEquiv (𝟙 V))) ≫
          cellApp c'.iso.hom (a := .mk (op V)) (hR.homEquiv (𝟙 V)) := by
  rw [← arrowApp_comp_modApp_iff M (a := .mk (op V)) (hR.homEquiv (𝟙 V))
      (homEquiv_sourceHom hX hR).symm (homEquiv_targetHom hX hR).symm,
    ← cancel_epi (hX.objAppIso c.hom (sourceHom hX hR)).hom, descentIso_hom, descentIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← hX.modApp_comp_objAppIso_hom, ← hX.modApp_comp_objAppIso_hom_assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← Category.assoc, cancel_mono]

end Hom

variable (H) in
/-- Evaluation of cocones at the universal object and the universal arrow of a representable
groupoid, as a functor to descent data. -/
-- The body is exposed because the statement of `toDescentDatum_map_hom` depends on it: the two
-- sides have the same type only by `toDescentDatum_obj` and `toDescentDatumObj_obj`.
@[expose, simps]
noncomputable def toDescentDatum : Cocone.{w'} G H ⥤ DescentDatum hX hR H where
  obj c := toDescentDatumObj hX hR c
  map m :=
    { hom := modApp m.hom (a := .mk (op U)) (hX.homEquiv (𝟙 U))
      comm := (descentIso_comp_map_modApp_iff hX hR m.hom).2 (m.comm _) }
  map_id _ := DescentDatum.hom_ext rfl
  map_comp _ _ := DescentDatum.hom_ext rfl

variable (H) in
/-- The object of `H(U)` underlying the descent datum of the cocone of a strong transformation `ψ`
is the value of `ψ` at the object of the pseudofunctor of `G` given by the universal object, and the
morphism underlying the image of a modification is its component at this object. -/
lemma ofStrongTransFunctor_comp_toDescentDatum_comp_forget :
    ofStrongTransFunctor G H ⋙ toDescentDatum.{w'} hX hR H ⋙ DescentDatum.forget hX hR H =
      StrongTrans.evaluation H (((ofObjects.{w'} G).app (.mk (op U))).toFunctor.obj
        ((ofPresheaf.objEquiv.{w'} (op U)).symm (hX.homEquiv (𝟙 U)))) :=
  (rfl)

/-- Morphisms of cocones are determined by their values at the universal object. -/
instance faithful_toDescentDatum : (toDescentDatum hX hR H).Faithful where
  map_injective {c c'} f g hfg := by
    have := isEquivalence_sectionEvaluation.{w'} H hX
    exact hom_ext ((sectionEvaluation.{w'} H (a := .mk (op U)) (hX.homEquiv (𝟙 U))).map_injective
      (congrArg DescentDatum.Hom.hom hfg))

/-- Every morphism between the descent data of two cocones comes from a morphism of cocones. -/
instance full_toDescentDatum : (toDescentDatum hX hR H).Full where
  map_surjective {c c'} ψ := by
    have := isEquivalence_sectionEvaluation.{w'} H hX
    obtain ⟨M, hM⟩ : ∃ M : c.hom ⟶ c'.hom,
        modApp M (a := .mk (op U)) (hX.homEquiv (𝟙 U)) = ψ.hom :=
      (sectionEvaluation.{w'} H (a := .mk (op U)) (hX.homEquiv (𝟙 U))).map_surjective ψ.hom
    refine ⟨⟨M, cellApp_comp_modApp_of_universal hR c.iso c'.iso M
      ((descentIso_comp_map_modApp_iff hX hR M).1 ?_)⟩, DescentDatum.hom_ext hM⟩
    rw [hM]
    exact ψ.comm

/-- Every descent datum for a representable groupoid comes from a cocone. -/
instance essSurj_toDescentDatum : (toDescentDatum hX hR H).EssSurj where
  mem_essImage D := by
    have := isEquivalence_sectionEvaluation.{w'} H hX
    have := isEquivalence_sectionEvaluation.{w'} H hR
    let E := sectionEvaluation.{w'} H (a := .mk (op U)) (hX.homEquiv (𝟙 U))
    let h : ofPresheaf.{w'} G.X ⟶ H := E.objPreimage D.obj
    let e : objApp h (a := .mk (op U)) (hX.homEquiv (𝟙 U)) ≅ D.obj := E.objObjPreimageIso D.obj
    -- The isomorphism of `D`, transported to the value of `h` at the universal object.
    let φ := (H.map (sourceHom hX hR).op.toLoc).toFunctor.mapIso e ≪≫ D.iso ≪≫
      (H.map (targetHom hX hR).op.toLoc).toFunctor.mapIso e.symm
    let ε : objApp h (a := .mk (op V)) (G.s.app _ (hR.homEquiv (𝟙 V))) ≅
        objApp h (a := .mk (op V)) (G.t.app _ (hR.homEquiv (𝟙 V))) :=
      objAppMapIso h (a := .mk (op V)) (homEquiv_sourceHom hX hR).symm ≪≫
        hX.objAppIso h (sourceHom hX hR) ≪≫ φ ≪≫ (hX.objAppIso h (targetHom hX hR)).symm ≪≫
          objAppMapIso h (a := .mk (op V)) (homEquiv_targetHom hX hR)
    let β : ofPresheafMap.{w'} G.s ≫ h ≅ ofPresheafMap.{w'} G.t ≫ h :=
      (sectionEvaluation.{w'} H (a := .mk (op V)) (hR.homEquiv (𝟙 V))).preimageIso ε
    have hβ : cellApp β.hom (a := .mk (op V)) (hR.homEquiv (𝟙 V)) = ε.hom :=
      (cellApp_def β.hom _).trans
        ((sectionEvaluation.{w'} H (a := .mk (op V)) (hR.homEquiv (𝟙 V))).map_preimage
          (X := ofPresheafMap.{w'} G.s ≫ h) (Y := ofPresheafMap.{w'} G.t ≫ h) ε.hom)
    have aux {D : Type _} [Category D] {X₁ X₂ X₃ X₄ : D} (k₁ : X₁ ⟶ X₂) (k₂ : X₂ ⟶ X₃)
        {k₃ : X₃ ⟶ X₄} {k₄ : X₄ ⟶ X₃} (hk : k₃ ≫ k₄ = 𝟙 _) :
        (k₁ ≫ k₂ ≫ k₃) ≫ k₄ = k₁ ≫ k₂ := by
      simp [hk]
    have hφ : (descentIso hX hR β).hom = φ.hom := by
      rw [descentIso_hom, arrowApp_def, hβ]
      simp [ε]
    refine ⟨⟨h, β, fun {a} r r' hrr' ↦ ?_⟩, ⟨DescentDatum.isoMk e ?_⟩⟩
    · obtain ⟨f, rfl⟩ := (hR.homEquiv (X := a.as.unop)).surjective r
      obtain ⟨g, rfl⟩ := (hR.homEquiv (X := a.as.unop)).surjective r'
      have hfg := (comp_targetHom_eq_comp_sourceHom_iff hX hR f g).2 hrr'
      refine (pullHom_compHom_descentIso_iff hX hR β f g hfg hrr').1 ?_
      -- Restriction of `φ` is restriction of the isomorphism of `D`, conjugated by `e`.
      have hφ' (k : a.as.unop ⟶ V) (x y : a.as.unop ⟶ U) (hx : k ≫ sourceHom hX hR = x)
          (hy : k ≫ targetHom hX hR = y) :
          pullHom (descentIso hX hR β).hom k x y hx hy =
            (H.map x.op.toLoc).toFunctor.map e.hom ≫ pullHom D.iso.hom k x y hx hy ≫
              (H.map y.op.toLoc).toFunctor.map e.inv := by
        rw [hφ, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, Iso.symm_hom,
          pullHom_comp _ _ k x x y hx hx hy, pullHom_comp _ _ k x y y hx hy hy, pullHom_map,
          pullHom_map]
      rw [hφ', hφ', hφ', D.pullHom_compHom f g hfg]
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_map_assoc]
    · exact (congrArg (· ≫ _) hφ).trans (aux _ _ (e.inv_hom_id_map _))

/-- **Cocones under a representable groupoid are descent data**: evaluation at the universal object
and the universal arrow is an equivalence from the category of cocones under `G` with values in
`H` to the category of objects of `H(U)` with descent data. -/
instance isEquivalence_toDescentDatum : (toDescentDatum hX hR H).IsEquivalence where

end Cocone

end TauCeti.CategoryTheory.GroupoidObject
