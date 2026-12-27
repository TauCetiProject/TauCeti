/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Representation.Basic

/-!
# Twists by cohomologous cocycles

Let `V` be a representation of a presheaf of groups `G` in a pseudofunctor `F`, and let `γ₁` and
`γ₂` be `1`-cocycles of `G` on a family of morphisms `f i : X i ⟶ S`. If `γ₁` and `γ₂` are
cohomologous by sections `α i` of `G` over `X i`, then the action of the `α i` identifies the twist
of `V` by `γ₁` with the twist of `V` by `γ₂`. The twist by the trivial cocycle is the canonical
descent datum of `V`. When descent along the family is effective, the objects associated with `V`
and with `γ₁` and `γ₂` are therefore isomorphic, and the object associated with `V` and the trivial
cocycle is `V` itself.

For the cocycle of a family of local sections of a torsor, this says that the associated object does
not depend on the sections, and that it is `V` for the trivial torsor.

## Main declarations

* `CategoryTheory.PresheafOfGroups.OneCohomologyRelation.twistIso`: twists by cohomologous cocycles
  are isomorphic, naturally in the representation.
* `CategoryTheory.PresheafOfGroups.OneCohomologyRelation.associatedIso`: the resulting isomorphism
  of associated objects, determined over each `X i` by `map_associatedIso_hom_app_comp`.
* `CategoryTheory.PresheafOfGroups.OneCocycle.twistOneIso`: the twist by the trivial cocycle is the
  canonical descent datum.
* `CategoryTheory.PresheafOfGroups.OneCocycle.associatedOneIso`: the object associated with the
  trivial cocycle is the underlying object of the representation. Over each `X i` it is given by
  `map_associatedOneIso_hom_app`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups I*, MPIM preprint 1985/9, 5.5 and 5.15, for
  the associated bundle of a homogeneous space, which is defined without choosing sections.
-/

public noncomputable section

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.PresheafOfGroups

open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

universe t v v' u u'

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {S : C}
  {G : (Over S)ᵒᵖ ⥤ GrpCat.{v'}} {ι : Type t} {X : ι → C} {f : ∀ i, X i ⟶ S}

namespace OneCohomologyRelation

variable {γ₁ γ₂ : OneCocycle G fun i ↦ Over.mk (f i)} {α : ZeroCochain G fun i ↦ Over.mk (f i)}
  (h : OneCohomologyRelation γ₁.toOneCochain γ₂.toOneCochain α)

/-- Cohomologous cocycles `γ₁` and `γ₂` give isomorphic twists: the isomorphism is over `X i` the
action of the section `α i` of `G` relating them. -/
def twistIso : (γ₁.twist : F.Representation G ⥤ _) ≅ γ₂.twist :=
  NatIso.ofComponents
    (fun V ↦ DescentData.isoMk (fun i ↦ V.action (f i) (α i)) fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
      rw [OneCocycle.twist_obj_hom, OneCocycle.twist_obj_hom]
      -- The objects of both twists over `X i` are by definition the pullbacks of `V.obj`.
      refine (DescentData.map_comp_conj_compIso_eq_conj_compIso_comp_map_iff q f₁ f₂ hf₁ hf₂
        _ _ _ _).mpr ?_
      rw [V.pullHom_action_hom f₁ (f i₁) q hf₁, V.pullHom_action_hom f₂ (f i₂) q hf₂,
        ← Iso.trans_hom, ← Iso.trans_hom, ← Representation.action_mul, ← Representation.action_mul]
      exact congrArg (fun g ↦ (V.action q g).hom)
        (h i₂ i₁ (Over.homMk f₂ hf₂ : Over.mk q ⟶ Over.mk (f i₂))
          (Over.homMk f₁ hf₁ : Over.mk q ⟶ Over.mk (f i₁))).symm)
    fun φ ↦ DescentData.hom_ext fun i ↦ by
      simp only [DescentData.comp_hom, OneCocycle.twist_map_hom]
      -- Only the names of the objects in the types differ, as above.
      exact (φ.comm (f i) (α i)).symm

@[simp]
lemma twistIso_hom_app_hom (V : F.Representation G) (i : ι) :
    (h.twistIso.hom.app V).hom i = (V.action (f i) (α i)).hom := (rfl)

@[simp]
lemma twistIso_inv_app_hom (V : F.Representation G) (i : ι) :
    (h.twistIso.inv.app V).hom i = (V.action (f i) (α i)).inv := (rfl)

section Associated

variable [(F.toDescentData f).IsEquivalence]

/-- Cohomologous cocycles `γ₁` and `γ₂` give isomorphic associated objects. Over `X i` the
isomorphism is the action of the section `α i` of `G` relating the cocycles
(`map_associatedIso_hom_app_comp`). -/
def associatedIso : (γ₁.associated : F.Representation G ⥤ _) ≅ γ₂.associated :=
  Functor.fullyFaithfulCancelRight (F.toDescentData f)
    (γ₁.associatedCompToDescentDataIso ≪≫ h.twistIso ≪≫ γ₂.associatedCompToDescentDataIso.symm)

/-- The isomorphism `associatedIso` is over `X i` the action of the section `α i` of `G`. -/
@[reassoc (attr := simp)]
lemma map_associatedIso_hom_app_comp (V : F.Representation G) (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.map (h.associatedIso.hom.app V) ≫
        (γ₂.associatedCompMapIso i).hom.app V =
      (γ₁.associatedCompMapIso i).hom.app V ≫ (V.action (f i) (α i)).hom := by
  have H : (F.toDescentData f).map (h.associatedIso.hom.app V) ≫
      γ₂.associatedCompToDescentDataIso.hom.app V =
        γ₁.associatedCompToDescentDataIso.hom.app V ≫ h.twistIso.hom.app V := by
    simp [associatedIso]
  have hi := congr(($H).hom i)
  rw [DescentData.comp_hom, DescentData.comp_hom, toDescentData_map_hom, twistIso_hom_app_hom] at hi
  rw [OneCocycle.associatedCompMapIso_hom_app, OneCocycle.associatedCompMapIso_hom_app]
  -- Only the types differ. They name the pullbacks through `toDescentData` and `twist` in `hi` and
  -- through `forget` in the goal, which agree by definition.
  exact hi

/-- The inverse of `associatedIso` is over `X i` the inverse of the action of the section `α i` of
`G`. -/
@[reassoc (attr := simp)]
lemma map_associatedIso_inv_app_comp (V : F.Representation G) (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.map (h.associatedIso.inv.app V) ≫
        (γ₁.associatedCompMapIso i).hom.app V =
      (γ₂.associatedCompMapIso i).hom.app V ≫ (V.action (f i) (α i)).inv := by
  have H : (F.map (f i).op.toLoc).toFunctor.map (h.associatedIso.inv.app V) ≫
      (F.map (f i).op.toLoc).toFunctor.map (h.associatedIso.hom.app V) ≫
        (γ₂.associatedCompMapIso i).hom.app V = (γ₂.associatedCompMapIso i).hom.app V := by
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  rw [map_associatedIso_hom_app_comp] at H
  -- `(forget F G).obj V` and `V.obj`, which agree by definition, both occur in the types.
  exact (Iso.eq_comp_inv _).mpr ((Category.assoc _ _ _).trans H)

end Associated

end OneCohomologyRelation

namespace OneCocycle

variable (F G f) in
/-- The twist by the trivial cocycle is the canonical descent datum of the underlying object. -/
def twistOneIso :
    (twist (1 : OneCocycle G fun i ↦ Over.mk (f i)) : F.Representation G ⥤ _) ≅
      Representation.forget F G ⋙ F.toDescentData f :=
  NatIso.ofComponents
    (fun V ↦ (toDescentDataIsoTwist 1 V (fun _ ↦ Iso.refl _) fun _ q _ _ _ _ _ _ ↦ by simp).symm)
    fun φ ↦ DescentData.hom_ext fun i ↦ by
      rw [DescentData.comp_hom, DescentData.comp_hom, Iso.symm_hom, Iso.symm_hom,
        toDescentDataIsoTwist_inv_hom, toDescentDataIsoTwist_inv_hom, twist_map_hom,
        Functor.comp_map, toDescentData_map_hom, Representation.forget_map]
      -- The objects of both descent data over `X i` are the pullbacks along `f i` by definition.
      exact (Category.comp_id _).trans (Category.id_comp _).symm

@[simp]
lemma twistOneIso_hom_app_hom (V : F.Representation G) (i : ι) :
    ((twistOneIso F G f).hom.app V).hom i = 𝟙 _ :=
  toDescentDataIsoTwist_inv_hom _ _ _ _ _

@[simp]
lemma twistOneIso_inv_app_hom (V : F.Representation G) (i : ι) :
    ((twistOneIso F G f).inv.app V).hom i = 𝟙 _ :=
  toDescentDataIsoTwist_hom_hom _ _ _ _ _

section Associated

variable [(F.toDescentData f).IsEquivalence]

variable (F G f) in
/-- The object associated with a representation `V` and the trivial cocycle is `V`. -/
def associatedOneIso :
    (associated (1 : OneCocycle G fun i ↦ Over.mk (f i)) : F.Representation G ⥤ _) ≅
      Representation.forget F G :=
  Functor.fullyFaithfulCancelRight (F.toDescentData f)
    (associatedCompToDescentDataIso 1 ≪≫ twistOneIso F G f)

/-- The isomorphism `associatedOneIso` is over `X i` the identification of the pullback of the
associated object with that of `V`. -/
@[simp]
lemma map_associatedOneIso_hom_app (V : F.Representation G) (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.map ((associatedOneIso F G f).hom.app V) =
      (associatedCompMapIso 1 i).hom.app V := by
  have H : (F.toDescentData f).map ((associatedOneIso F G f).hom.app V) =
      (associatedCompToDescentDataIso 1).hom.app V ≫ (twistOneIso F G f).hom.app V := by
    simp [associatedOneIso]
  have hi := congr(($H).hom i)
  rw [DescentData.comp_hom, toDescentData_map_hom, twistOneIso_hom_app_hom] at hi
  rw [associatedCompMapIso_hom_app]
  -- As in the proof for cohomologous cocycles, only the names of the objects in the types differ.
  exact hi.trans (Category.comp_id _)

/-- The inverse of `associatedOneIso` is over `X i` the inverse of the identification of the
pullback of the associated object with that of `V`. -/
@[simp]
lemma map_associatedOneIso_inv_app (V : F.Representation G) (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.map ((associatedOneIso F G f).inv.app V) =
      (associatedCompMapIso 1 i).inv.app V := by
  have H : (F.map (f i).op.toLoc).toFunctor.mapIso ((associatedOneIso F G f).app V) =
      (associatedCompMapIso 1 i).app V :=
    Iso.ext (by simp)
  simpa using congr(($H).inv)

end Associated

end OneCocycle

end CategoryTheory.PresheafOfGroups
