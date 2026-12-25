/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Representation.Basic

/-!
# Associated objects and refinements of the family

Let `V` be a representation of a presheaf of groups `G` in a pseudofunctor `F`, and let `γ` be a
`1`-cocycle of `G` on a family of morphisms `f i : X i ⟶ S`. Let `g k : Y k ⟶ S` be another family
with morphisms `r k : Y k ⟶ X (α k)` over `S`, and let `δ` be the restriction of `γ` along the
`r k`. The restriction along the `r k` of the twist of `V` by `γ`, as a descent datum, is then the
twist of `V` by `δ`. When descent along both families is effective, the objects associated with `V`
and with `γ` and `δ` are isomorphic. Over `Y k` the isomorphism is the restriction along `r k` of
the identification of the associated object with `V`.

For a subfamily of `f`, take identities for the `r k`. The objects associated with cocycles on two
families can be compared through a cocycle on their disjoint union which restricts to both, if
descent along the disjoint union is effective as well. For the cocycles of local sections of a
torsor there is always one, given by all the sections together.

Effectiveness of descent along `g` is a separate hypothesis. For a stack and covering families it
holds by `CategoryTheory.Pseudofunctor.isEquivalence_toDescentData`.

## Main declarations

* `CategoryTheory.PresheafOfGroups.OneCocycle.twistRefinementIso`: the restriction of the twist by
  `γ` is the twist by `δ`, naturally in the representation. No effectiveness is needed.
* `CategoryTheory.PresheafOfGroups.OneCocycle.associatedRefinementIso`: the isomorphism of
  associated objects, natural in the representation. It is determined by
  `map_associatedRefinementIso_hom_app_comp`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups I*, MPIM preprint 1985/9, 5.10 and 5.15, for
  the associated sheaf of a homogeneous space, which is defined without choosing a covering.
-/

public noncomputable section

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.PresheafOfGroups.OneCocycle

open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

universe t t' v v' u u'

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {S : C}
  {G : (Over S)ᵒᵖ ⥤ GrpCat.{v'}} {ι : Type t} {X : ι → C} {f : ∀ i, X i ⟶ S}
  {κ : Type t'} {Y : κ → C} {g : ∀ k, Y k ⟶ S}
  {γ : OneCocycle G fun i ↦ Over.mk (f i)} {δ : OneCocycle G fun k ↦ Over.mk (g k)}
  (α : κ → ι) (r : ∀ k, Over.mk (g k) ⟶ Over.mk (f (α k)))
  (h : ∀ (k l : κ) ⦃T : Over S⦄ (a : T ⟶ Over.mk (g k)) (b : T ⟶ Over.mk (g l)),
    δ.ev k l a b = γ.ev (α k) (α l) (a ≫ r k) (b ≫ r l))
include h

/-- The hypothesis `h` for morphisms of `Over S` given by morphisms `a` and `b` in `C`: the value of
`δ` on `(a, b)` is the value of `γ` on their composites with the `r k`. -/
private lemma ev_homMk ⦃Z : C⦄ (q : Z ⟶ S) ⦃k l : κ⦄ (a : Z ⟶ Y k) (b : Z ⟶ Y l)
    (ha : a ≫ g k = q) (hb : b ≫ g l = q) (ha' : (a ≫ (r k).left) ≫ f (α k) = q)
    (hb' : (b ≫ (r l).left) ≫ f (α l) = q) :
    δ.ev k l (Over.homMk a ha : Over.mk q ⟶ Over.mk (g k)) (Over.homMk b hb) =
      γ.ev (α k) (α l) (Over.homMk (a ≫ (r k).left) ha') (Over.homMk (b ≫ (r l).left) hb') := by
  have hac : (Over.homMk a ha : Over.mk q ⟶ Over.mk (g k)) ≫ r k =
      Over.homMk (a ≫ (r k).left) ha' := by ext; simp
  have hbc : (Over.homMk b hb : Over.mk q ⟶ Over.mk (g l)) ≫ r l =
      Over.homMk (b ≫ (r l).left) hb' := by ext; simp
  rw [h, hac, hbc]

/-- If `δ` is the restriction of the cocycle `γ` along the morphisms `r k`, then the restriction of
the twist by `γ` along the `r k` is the twist by `δ`, naturally in the representation. Over `Y k`
the isomorphism is the composition isomorphism of `F`. -/
def twistRefinementIso :
    γ.twist ⋙ DescentData.pullFunctor F (f' := g) (p := 𝟙 S) (p' := fun k ↦ (r k).left)
        (fun k ↦ (Over.w (r k)).trans (Category.comp_id (g k)).symm) ≅
      (δ.twist : F.Representation G ⥤ _) :=
  NatIso.ofComponents
    (fun V ↦ DescentData.isoMk
      (fun k ↦ (F.compIso (f (α k)).op (r k).left.op (g k).op
        (by exact congrArg Quiver.Hom.op (Over.w (r k))) V.obj).symm)
      fun Z q k₁ k₂ g₁ g₂ hg₁ hg₂ ↦ by
        have hw (k : κ) (a : Z ⟶ Y k) (ha : a ≫ g k = q) : (a ≫ (r k).left) ≫ f (α k) = q := by
          rw [Category.assoc, ← ha]
          exact congrArg (a ≫ ·) (Over.w (r k))
        have hr (k : κ) : (f (α k)).op ≫ (r k).left.op = (g k).op :=
          congrArg Quiver.Hom.op (Over.w (r k))
        have hq₁ : (g k₁).op ≫ g₁.op = q.op := by rw [← op_comp, hg₁]
        have hq₂ : (g k₂).op ≫ g₂.op = q.op := by rw [← op_comp, hg₂]
        have hf₁ : (f (α k₁)).op ≫ (g₁ ≫ (r k₁).left).op = q.op := by rw [← op_comp, hw k₁ g₁ hg₁]
        have hf₂ : (f (α k₂)).op ≫ (g₂ ≫ (r k₂).left).op = q.op := by rw [← op_comp, hw k₂ g₂ hg₂]
        have h₁ := F.map_compIso_inv_comp_compIso_inv _ _ g₁.op _ (g₁ ≫ (r k₁).left).op _
          (hr k₁) rfl hq₁ V.obj
        have h₂ := F.compIso_hom_comp_map_compIso_hom _ _ g₂.op _ (g₂ ≫ (r k₂).left).op _
          (hr k₂) rfl hq₂ V.obj
        rw [← Functor.mapIso_hom, ← Iso.eq_comp_inv, Functor.mapIso_inv] at h₂
        have hD := DescentData.pullFunctor_obj_hom_eq (f := f) (f' := g) (p' := fun k ↦ (r k).left)
          (fun k ↦ (Over.w (r k)).trans (Category.comp_id (g k)).symm) (γ.twist.obj V)
          q g₁ g₂ q _ _ hg₁ hg₂ (Category.comp_id q) rfl rfl
        rw [twist_obj_hom] at hD
        rw [twist_obj_hom,
          ev_homMk α r h q g₂ g₁ hg₂ hg₁ (hw k₂ g₂ hg₂) (hw k₁ g₁ hg₁)]
        have key (a : (F.map q.op.toLoc).toFunctor.obj V.obj ⟶
            (F.map q.op.toLoc).toFunctor.obj V.obj) :
            (F.map g₁.op.toLoc).toFunctor.map (F.compIso _ _ _ (hr k₁) V.obj).inv ≫
                (F.compIso _ _ _ hq₁ V.obj).inv ≫ a ≫ (F.compIso _ _ _ hq₂ V.obj).hom =
              ((F.compIso (r k₁).left.op g₁.op (g₁ ≫ (r k₁).left).op rfl _).inv ≫
                ((F.compIso _ _ _ hf₁ V.obj).inv ≫ a ≫ (F.compIso _ _ _ hf₂ V.obj).hom) ≫
                  (F.compIso (r k₂).left.op g₂.op (g₂ ≫ (r k₂).left).op rfl _).hom) ≫
                (F.map g₂.op.toLoc).toFunctor.map (F.compIso _ _ _ (hr k₂) V.obj).inv := by
          rw [reassoc_of% h₁, h₂]
          simp only [Category.assoc]
        -- The objects of the restricted twist are iterated pullbacks of `V.obj` by definition.
        exact (key _).trans (congrArg (· ≫ _) hD).symm)
    fun {V W} φ ↦ DescentData.hom_ext fun k ↦ by
      rw [DescentData.comp_hom, DescentData.comp_hom, Functor.comp_map,
        DescentData.pullFunctor_map_hom, twist_map_hom, twist_map_hom]
      -- As above, the objects are pullbacks of `V.obj` and `W.obj` by definition.
      exact F.compIso_inv_naturality _ _ _ (by exact congrArg Quiver.Hom.op (Over.w (r k))) φ.hom

@[simp]
lemma twistRefinementIso_hom_app_hom (V : F.Representation G) (k : κ) :
    ((twistRefinementIso α r h).hom.app V).hom k =
      (F.compIso (f (α k)).op (r k).left.op (g k).op
        (by exact congrArg Quiver.Hom.op (Over.w (r k))) V.obj).inv := (rfl)

@[simp]
lemma twistRefinementIso_inv_app_hom (V : F.Representation G) (k : κ) :
    ((twistRefinementIso α r h).inv.app V).hom k =
      (F.compIso (f (α k)).op (r k).left.op (g k).op
        (by exact congrArg Quiver.Hom.op (Over.w (r k))) V.obj).hom := (rfl)

variable [(F.toDescentData f).IsEquivalence] [(F.toDescentData g).IsEquivalence]

/-- **Independence of the family.** If the cocycle `δ` on a refinement of the family `f` is the
restriction of `γ`, then the objects associated with `γ` and with `δ` are isomorphic, naturally in
the representation. -/
def associatedRefinementIso : (γ.associated : F.Representation G ⥤ _) ≅ δ.associated :=
  Functor.fullyFaithfulCancelRight (F.toDescentData g)
    (Functor.isoWhiskerLeft γ.associated (DescentData.toDescentDataCompPullFunctorIdIso F (f := f)
        fun k ↦ (Over.w (r k)).trans (Category.comp_id (g k)).symm).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight γ.associatedCompToDescentDataIso _ ≪≫
      twistRefinementIso α r h ≪≫ δ.associatedCompToDescentDataIso.symm)

/-- Over `Y k`, the isomorphism `associatedRefinementIso` is the restriction along `r k` of the
identification over `X (α k)` of the associated object with `V`. By `associated_hom_ext` this
characterizes it. -/
@[reassoc (attr := simp)]
lemma map_associatedRefinementIso_hom_app_comp (V : F.Representation G) (k : κ) :
    (F.map (g k).op.toLoc).toFunctor.map ((associatedRefinementIso α r h).hom.app V) ≫
        (δ.associatedCompMapIso k).hom.app V =
      pullHom (M₂ := V.obj) ((γ.associatedCompMapIso (α k)).hom.app V) (r k).left (g k) (g k)
        (Over.w (r k)) (Over.w (r k)) := by
  have H : (F.toDescentData g).map ((associatedRefinementIso α r h).hom.app V) ≫
      δ.associatedCompToDescentDataIso.hom.app V =
        (DescentData.toDescentDataCompPullFunctorIdIso F (f := f)
          fun k ↦ (Over.w (r k)).trans (Category.comp_id (g k)).symm).inv.app _ ≫
          (DescentData.pullFunctor F _).map (γ.associatedCompToDescentDataIso.hom.app V) ≫
            (twistRefinementIso α r h).hom.app V := by
    simp [associatedRefinementIso]
  have hk := congr(($H).hom k)
  rw [DescentData.comp_hom, DescentData.comp_hom, DescentData.comp_hom, toDescentData_map_hom,
    DescentData.toDescentDataCompPullFunctorIdIso_inv_app_hom, DescentData.pullFunctor_map_hom,
    twistRefinementIso_hom_app_hom] at hk
  rw [associatedCompMapIso_hom_app, associatedCompMapIso_hom_app]
  -- Only the names of the pullbacks in the types differ, as in `associatedCompMapIso_hom_app`.
  exact hk.trans (pullHom_eq_compIso _ _ _ _ _ _).symm

/-- The inverse of `associatedRefinementIso` is over `Y k` compatible with the same identifications
with `V`. -/
@[reassoc (attr := simp)]
lemma map_associatedRefinementIso_inv_app_comp (V : F.Representation G) (k : κ) :
    (F.map (g k).op.toLoc).toFunctor.map ((associatedRefinementIso α r h).inv.app V) ≫
        pullHom (M₂ := V.obj) ((γ.associatedCompMapIso (α k)).hom.app V) (r k).left (g k) (g k)
          (Over.w (r k)) (Over.w (r k)) =
      (δ.associatedCompMapIso k).hom.app V := by
  have H : (F.map (g k).op.toLoc).toFunctor.map ((associatedRefinementIso α r h).inv.app V) ≫
      (F.map (g k).op.toLoc).toFunctor.map ((associatedRefinementIso α r h).hom.app V) ≫
        (δ.associatedCompMapIso k).hom.app V = (δ.associatedCompMapIso k).hom.app V := by
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  rwa [map_associatedRefinementIso_hom_app_comp] at H

end CategoryTheory.PresheafOfGroups.OneCocycle
