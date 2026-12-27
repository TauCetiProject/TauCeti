/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Basic
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.HomGroupoid
public import TauCeti.CategoryTheory.Sites.Descent.Gerbe.LocalCovers
public import TauCeti.CategoryTheory.Sites.Descent.Modification
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Evaluation of band-preserving transformations at a neutralization

Let a gerbe `F` have an object `x` over a terminal object `S` of its site. Evaluation at `x`
is fully faithful on band-preserving transformations into a banded prestack in groupoids with
the same band. An arrow between the images of `x` determines the components of a modification
by restriction, transport along local isomorphisms, and descent for morphisms.

## Main declarations

* `componentFunctorFullyFaithful`: evaluation at an object over the terminal object of a site
  is fully faithful on band-preserving transformations from a gerbe.
* `componentFunctorFullyFaithfulOfIsomCover`: the version for a source with groupoid fibres in
  which every object is locally isomorphic to a pullback of the chosen object.
* `componentFunctor_faithful_of_isomCover`: faithfulness of evaluation under the same local
  isomorphy, without assuming that the fibres are groupoids.
* `componentFunctorFullyFaithfulOfIsomCover_preimage_app`: the formula for the lift of an
  evaluated morphism along any isomorphism chart.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Remark 31.5
* [Lawrence Breen](https://www.numdam.org/item/AST_1994__225__1_0.pdf),
  *On the classification of 2-gerbes and 2-stacks*,
  Proposition 2.14
-/

public section

noncomputable section

universe w v u v' u'

open CategoryTheory Opposite Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}
  {X Y : HomCategory bF bG} {S : C} (hS : IsTerminal S) {x : F.obj (.mk (op S))}
  (p : (X.obj.app (.mk (op S))).toFunctor.obj x ⟶ (Y.obj.app (.mk (op S))).toFunctor.obj x)

-- Transport a pullback of the given arrow to a local image of another object.
private def localComponent {U T : C} {y : F.obj (.mk (op U))} {g : T ⟶ U}
    (e : (F.map (hS.from T).op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj y) :
    (G.map g.op.toLoc).toFunctor.obj ((X.obj.app (.mk (op U))).toFunctor.obj y) ⟶
      (G.map g.op.toLoc).toFunctor.obj ((Y.obj.app (.mk (op U))).toFunctor.obj y) :=
  X.obj.mapPullHom e.inv ≫ (G.map (hS.from T).op.toLoc).toFunctor.map p ≫ Y.obj.mapPullHom e.hom

private lemma localComponent_square {U T : C} {y : F.obj (.mk (op U))} {g : T ⟶ U}
    (e : (F.map (hS.from T).op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj y) :
    X.obj.mapPullHom e.hom ≫ localComponent hS p e =
      (G.map (hS.from T).op.toLoc).toFunctor.map p ≫ Y.obj.mapPullHom e.hom := by
  simp [localComponent, ← StrongTrans.mapPullHom_comp_assoc]

-- Both endpoints preserve the same band, so changing a local isomorphism has no effect.
private lemma localComponent_independent {U T : C} {y : F.obj (.mk (op U))} {g : T ⟶ U}
    [IsGroupoid (G.obj (.mk (op T)))]
    (e d : (F.map (hS.from T).op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj y) :
    localComponent hS p e = localComponent hS p d := by
  let a := bF.difference d e
  have he : bF.homAct d.hom a = e.hom := by
    rw [bF.homAct_hom, bF.act_difference]
  rw [← cancel_epi (X.obj.mapPullHom d.hom), localComponent_square]
  have h := localComponent_square hS p e
  rw [← he, BandCompatible.mapPullHom_homAct bG (𝟙 A) X.obj,
    BandCompatible.mapPullHom_homAct bG (𝟙 A) Y.obj] at h
  have ha : Multiplicative.ofAdd ((𝟙 A : A ⟶ A).hom.app (op T) a.toAdd) = a := by
    simp only [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, AddCommGrpCat.hom_id,
      AddMonoidHom.id_apply, ofAdd_toAdd]
  rw [ha, bG.homAct_comp, bG.comp_homAct, bG.homAct_def, bG.homAct_def] at h
  exact (cancel_mono ((bG.mulEquiv T _ a).asIso.hom)).1 h

private lemma pullHom_localComponent {U T W : C}
    {y : F.obj (.mk (op U))} {g : T ⟶ U}
    (e : (F.map (hS.from T).op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj y)
    (r : W ⟶ T) :
    pullHom (localComponent hS p e) r (r ≫ g) (r ≫ g) =
      localComponent hS p (asIso (pullHom e.hom r (hS.from W) (r ≫ g)
        (hS.hom_ext _ _) rfl)) := by
  simp only [localComponent, pullHom_comp _ _ r (r ≫ g) (hS.from W) (r ≫ g)
    rfl (hS.hom_ext _ _) rfl, pullHom_comp _ _ r (hS.from W) (hS.from W) (r ≫ g)
    (hS.hom_ext _ _) (hS.hom_ext _ _) rfl, ← StrongTrans.mapPullHom_pullHom, pullHom_map,
    asIso_hom, asIso_inv, inv_pullHom]
  rw [IsIso.inv_eq_of_hom_inv_id e.hom_inv_id]

private def chartIso {U T : C} {y : F.obj (.mk (op U))} {g : T ⟶ U}
    (hg : GerbeLocalCovers.isomCover F ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y g) :
    (F.map (hS.from T).op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj y :=
  F.compIso (hS.from U).op g.op (hS.from T).op
    (by rw [← op_comp, hS.hom_ext (g ≫ hS.from U)]) x ≪≫
    ((GerbeLocalCovers.mem_isomCover_iff _ _ g).1 hg).some

section LocallyConnected

variable [∀ U : C, IsGroupoid (F.obj (.mk (op U)))]
  [∀ U : C, IsGroupoid (G.obj (.mk (op U)))] [G.IsPrestack J]

variable (hcover : ∀ (U : C) (y : F.obj (.mk (op U))),
  GerbeLocalCovers.isomCover F ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y ∈ J U)

omit [∀ U : C, IsGroupoid (F.obj (.mk (op U)))] in
include hcover in
private lemma exists_component {U : C} (y : F.obj (.mk (op U))) :
    ∃ q : (X.obj.app (.mk (op U))).toFunctor.obj y ⟶ (Y.obj.app (.mk (op U))).toFunctor.obj y,
      ∀ ⦃T : C⦄ (g : T ⟶ U)
        (e : (F.map (hS.from T).op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj y),
        (G.map g.op.toLoc).toFunctor.map q = localComponent hS p e := by
  obtain ⟨q, hq⟩ := IsPrestack.exists_map_eq (hcover U y)
    (fun _ g hg ↦ localComponent hS p (chartIso hS hg)) (fun T g hg W r g' hg' h ↦ by
      subst g'
      rw [pullHom_localComponent]
      exact localComponent_independent hS p _ _)
  refine ⟨q, fun T g e ↦ ?_⟩
  have hg : GerbeLocalCovers.isomCover F ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y g :=
    (GerbeLocalCovers.mem_isomCover_iff _ _ g).2 ⟨(F.compIso (hS.from U).op g.op (hS.from T).op
      (by rw [← op_comp, hS.hom_ext (g ≫ hS.from U)]) x).symm ≪≫ e⟩
  exact (hq g hg).trans (localComponent_independent hS p _ _)

private def extendComponent {U : C} (y : F.obj (.mk (op U))) :
    (X.obj.app (.mk (op U))).toFunctor.obj y ⟶ (Y.obj.app (.mk (op U))).toFunctor.obj y :=
  (exists_component hS p hcover y).choose

omit [∀ U : C, IsGroupoid (F.obj (.mk (op U)))] in
private lemma map_extendComponent {U T : C} (y : F.obj (.mk (op U))) (g : T ⟶ U)
    (e : (F.map (hS.from T).op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj y) :
    (G.map g.op.toLoc).toFunctor.map (extendComponent hS p hcover y) = localComponent hS p e :=
  (exists_component hS p hcover y).choose_spec g e

include hcover in
private lemma extendComponent_naturality {U V T : C} {y : F.obj (.mk (op U))}
    {z : F.obj (.mk (op V))} {f : T ⟶ U} {g : T ⟶ V}
    (a : (F.map f.op.toLoc).toFunctor.obj y ⟶ (F.map g.op.toLoc).toFunctor.obj z) :
    (G.map f.op.toLoc).toFunctor.map (extendComponent hS p hcover y) ≫ Y.obj.mapPullHom a =
      X.obj.mapPullHom a ≫ (G.map g.op.toLoc).toFunctor.map (extendComponent hS p hcover z) := by
  refine IsPrestack.pullHom_ext (hcover T ((F.map f.op.toLoc).toFunctor.obj y)) fun W r hr ↦ ?_
  let e := chartIso hS hr ≪≫
    (F.compIso f.op r.op (r ≫ f).op op_comp.symm y).symm
  obtain ⟨a', ha'⟩ : ∃ a' : (F.map (r ≫ f).op.toLoc).toFunctor.obj y ≅
      (F.map (r ≫ g).op.toLoc).toFunctor.obj z, a'.hom = pullHom a r (r ≫ f) (r ≫ g) rfl rfl :=
    ⟨asIso _, asIso_hom _⟩
  rw [pullHom_comp _ _ r (r ≫ f) (r ≫ f) (r ≫ g),
    pullHom_comp _ _ r (r ≫ f) (r ≫ g) (r ≫ g),
    pullHom_map, pullHom_map,
    map_extendComponent hS p hcover y (r ≫ f) e,
    map_extendComponent hS p hcover z (r ≫ g) (e ≪≫ a')]
  -- The remaining equality is conjugation along the composite chart.
  simp only [← StrongTrans.mapPullHom_pullHom, ← ha', localComponent, Iso.trans_inv,
    Iso.trans_hom, StrongTrans.mapPullHom_comp, Category.assoc]
  rw [← StrongTrans.mapPullHom_comp_assoc, Iso.hom_inv_id, StrongTrans.mapPullHom_id,
    Category.id_comp]

include hcover in
private lemma extendComponent_fiber_naturality {U : C} {y z : F.obj (.mk (op U))} (a : y ⟶ z) :
    (X.obj.app (.mk (op U))).toFunctor.map a ≫ extendComponent hS p hcover z =
      extendComponent hS p hcover y ≫ (Y.obj.app (.mk (op U))).toFunctor.map a := by
  refine IsPrestack.hom_ext (hcover U y) fun T g _hg ↦ ?_
  have h := extendComponent_naturality hS p hcover ((F.map g.op.toLoc).toFunctor.map a)
  simp only [StrongTrans.mapPullHom_map] at h
  rw [Functor.map_comp, Functor.map_comp]
  exact h.symm

include hcover in
private lemma extendComponent_modification {U V : C} (f : V ⟶ U) (y : F.obj (.mk (op U))) :
    extendComponent hS p hcover ((F.map f.op.toLoc).toFunctor.obj y) ≫
        (Y.obj.naturalityObjIso f.op.toLoc y).hom =
      (X.obj.naturalityObjIso f.op.toLoc y).hom ≫
        (G.map f.op.toLoc).toFunctor.map (extendComponent hS p hcover y) := by
  rw [StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_hom]
  refine IsPrestack.hom_ext (J.top_mem V) fun W g _ ↦ ?_
  have h := extendComponent_naturality hS p hcover (f := g) (g := g ≫ f)
    (y := (F.map f.op.toLoc).toFunctor.obj y) (z := y)
    ((F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl).inv.toNatTrans.app y)
  rw [StrongTrans.mapPullHom_mapComp'_inv X.obj f g (g ≫ f) rfl,
    StrongTrans.mapPullHom_mapComp'_inv Y.obj f g (g ≫ f) rfl, Category.assoc,
    ← G.mapComp'_inv_naturality f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl] at h
  rw [Functor.map_comp, Functor.map_comp]
  exact (cancel_mono ((G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl).inv.toNatTrans.app
    _)).1 (by simpa only [Category.assoc] using h)

private def extendModification : X ⟶ Y :=
  ObjectProperty.homMk <| StrongTrans.homOfNatTrans
    (fun a ↦
      { app y := extendComponent hS p hcover (U := a.as.unop) y
        naturality _ _ a := extendComponent_fiber_naturality hS p hcover a })
    fun _ _ f y ↦ extendComponent_modification hS p hcover f.as.unop y

private lemma extendModification_app {U : C} (y : F.obj (.mk (op U))) :
    ((extendModification hS p hcover).hom.as.app (.mk (op U))).toNatTrans.app y =
      extendComponent hS p hcover y :=
  NatTrans.congr_app (StrongTrans.homOfNatTrans_as_app _ _ _) y

omit [∀ U : C, IsGroupoid (F.obj (.mk (op U)))] in
private lemma extendComponent_self : extendComponent hS p hcover x = p := by
  refine IsPrestack.hom_ext (J.top_mem S) fun T g _ ↦ ?_
  have hg : g = hS.from T := hS.hom_ext _ _
  subst g
  rw [map_extendComponent hS p hcover x _ (Iso.refl _)]
  simp only [localComponent, Iso.refl_inv, Iso.refl_hom, StrongTrans.mapPullHom_id,
    Category.id_comp, Category.comp_id]

private lemma extendModification_eval :
    (componentFunctor bF bG S x).map (extendModification hS p hcover) = p := by
  rw [componentFunctor_map, extendModification_app, extendComponent_self]

omit [∀ U : C, IsGroupoid (F.obj (.mk (op U)))]
  [∀ U : C, IsGroupoid (G.obj (.mk (op U)))] in
include hcover in
/-- Evaluation at an object over a terminal site object is faithful on band-preserving
transformations if every object of the source is locally isomorphic to a pullback of that object.
Neither the source nor the target needs groupoid fibres. This is `StrongTrans.hom_ext_of_isomCover`
for band-preserving transformations. -/
theorem componentFunctor_faithful_of_isomCover : (componentFunctor bF bG S x).Faithful := by
  refine ⟨fun {X Y m n} h ↦ ObjectProperty.hom_ext _
    (StrongTrans.hom_ext_of_isomCover hS hcover ?_)⟩
  rwa [componentFunctor_map, componentFunctor_map] at h

/-- Evaluation at an object over a terminal site object is fully faithful for band-preserving
transformations if the source has groupoid fibres and every object of the source is locally
isomorphic to a pullback of that object. The target is a banded prestack in groupoids. -/
def componentFunctorFullyFaithfulOfIsomCover :
    (componentFunctor bF bG S x).FullyFaithful where
  preimage := fun p ↦ extendModification hS p hcover
  map_preimage := fun p ↦ extendModification_eval hS p hcover
  preimage_map := fun m ↦ (componentFunctor_faithful_of_isomCover hS hcover).map_injective
    (extendModification_eval hS ((componentFunctor bF bG S x).map m) hcover)

/-- On a local isomorphism chart, the extension of an arrow at the neutralization is obtained by
pulling back the arrow and transporting its endpoints along the images of the chart. -/
lemma componentFunctorFullyFaithfulOfIsomCover_preimage_app {U T : C} (y : F.obj (.mk (op U)))
    (g : T ⟶ U)
    (e : (F.map (hS.from T).op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj y) :
    (G.map g.op.toLoc).toFunctor.map
        ((((componentFunctorFullyFaithfulOfIsomCover hS hcover).preimage p).hom.as.app
          (.mk (op U))).toNatTrans.app y) =
      X.obj.mapPullHom e.inv ≫ (G.map (hS.from T).op.toLoc).toFunctor.map p ≫
        Y.obj.mapPullHom e.hom :=
  (congrArg (G.map g.op.toLoc).toFunctor.map (extendModification_app hS p hcover y)).trans
    (map_extendComponent hS p hcover y g e)

end LocallyConnected

variable [∀ U : C, IsGroupoid (G.obj (.mk (op U)))] [G.IsPrestack J]

/-- For a gerbe with an object over a terminal site object, evaluation at that object is fully
faithful on the category of band-preserving transformations into a banded prestack in groupoids. -/
abbrev componentFunctorFullyFaithful [F.IsGerbe J] :
    (componentFunctor bF bG S x).FullyFaithful :=
  componentFunctorFullyFaithfulOfIsomCover hS fun _ _ ↦ GerbeLocalCovers.isomCover_mem _ _

end CategoryTheory.Pseudofunctor.BandedMorphism
