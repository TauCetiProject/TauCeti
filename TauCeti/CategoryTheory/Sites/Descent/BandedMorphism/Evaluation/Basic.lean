/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Basic
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.HomGroupoid
public import TauCeti.CategoryTheory.Sites.Descent.Gerbe.LocalCovers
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
* `componentFunctorFullyFaithfulOfIsomCover`: the version using only local isomorphy to the
  pullbacks of the chosen object in the source.
* `componentFunctorFullyFaithfulOfIsomCover_preimage_app`: the formula for the lift of an
  evaluated morphism along any isomorphism chart.

## References

* [Martin Olsson, *Stacks* (lecture notes)](https://stacky.net/files/written/Stacks/Stacks.pdf),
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
  have ha : Multiplicative.ofAdd ((𝟙 A : A ⟶ A).hom.app (op T) a.toAdd) = a := rfl
  rw [ha, bG.homAct_comp, bG.comp_homAct, bG.homAct_def, bG.homAct_def] at h
  exact (cancel_mono ((bG.mulEquiv T _ a).asIso.hom)).1 h

private lemma pullHom_localComponent {U T W : C}
    {y : F.obj (.mk (op U))} {g : T ⟶ U}
    (e : (F.map (hS.from T).op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj y)
    (r : W ⟶ T) :
    letI : IsIso (pullHom e.hom r (hS.from W) (r ≫ g) (hS.hom_ext _ _) rfl) :=
      (isIso_pullHom_iff e.hom r (hS.from W) (r ≫ g) (hS.hom_ext _ _) rfl).2 inferInstance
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
  let a' := asIso (pullHom a r (r ≫ f) (r ≫ g) rfl rfl)
  rw [pullHom_comp _ _ r (r ≫ f) (r ≫ f) (r ≫ g),
    pullHom_comp _ _ r (r ≫ f) (r ≫ g) (r ≫ g),
    pullHom_map, pullHom_map,
    map_extendComponent hS p hcover y (r ≫ f) e,
    map_extendComponent hS p hcover z (r ≫ g) (e ≪≫ a')]
  simp only [← StrongTrans.mapPullHom_pullHom]
  -- The remaining equality is conjugation along the composite chart.
  change localComponent hS p e ≫ Y.obj.mapPullHom a'.hom =
    X.obj.mapPullHom a'.hom ≫ localComponent hS p (e ≪≫ a')
  simp only [localComponent, Iso.trans_inv, Iso.trans_hom, StrongTrans.mapPullHom_comp,
    Category.assoc]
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
        (Y.obj.naturality f.op.toLoc).hom.toNatTrans.app y =
      (X.obj.naturality f.op.toLoc).hom.toNatTrans.app y ≫
        (G.map f.op.toLoc).toFunctor.map (extendComponent hS p hcover y) := by
  let z := (F.map f.op.toLoc).toFunctor.obj y
  let i := F.mapId' (𝟙 V).op.toLoc rfl
  let j := G.mapId' (𝟙 V).op.toLoc rfl
  have h := extendComponent_naturality hS p hcover (f := f) (g := 𝟙 V) (y := y) (z := z)
    (i.inv.toNatTrans.app z)
  have hu (Z : HomCategory bF bG) :
      Z.obj.mapPullHom (f₁ := f) (f₂ := 𝟙 V) (M₁ := y) (M₂ := z)
          (i.inv.toNatTrans.app z) =
        (Z.obj.naturality f.op.toLoc).inv.toNatTrans.app y ≫
          j.inv.toNatTrans.app ((Z.obj.app (.mk (op V))).toFunctor.obj z) := by
    rw [StrongTrans.mapPullHom_def, ← cancel_mono (j.hom.toNatTrans.app _)]
    simp only [Category.assoc, j, i, Cat.Hom.inv_hom_id_toNatTrans_app]
    rw [StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app Z.obj (𝟙 V).op.toLoc rfl z,
      ← Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app]
    -- The identity functor in Cat reduces to the identity only after unfolding.
    erw [Functor.map_id]
    rfl
  rw [hu X, hu Y] at h
  have hn := j.inv.toNatTrans.naturality (extendComponent hS p hcover z)
  simp only [Cat.Hom.id_toFunctor, Functor.id_map] at hn
  simp only [Category.assoc] at h
  rw [← hn] at h
  have h' : (G.map f.op.toLoc).toFunctor.map (extendComponent hS p hcover y) ≫
      (Y.obj.naturality f.op.toLoc).inv.toNatTrans.app y =
      (X.obj.naturality f.op.toLoc).inv.toNatTrans.app y ≫ extendComponent hS p hcover z :=
    (cancel_mono (j.inv.toNatTrans.app _)).1 (by simpa only [Category.assoc] using h)
  rw [← cancel_epi ((X.obj.naturality f.op.toLoc).inv.toNatTrans.app y)]
  rw [← reassoc_of% h']
  simp

private def extendModification : X ⟶ Y :=
  ObjectProperty.homMk ⟨{
    app a := ⟨{app y := extendComponent hS p hcover (U := a.as.unop) y
               naturality _ _ a := extendComponent_fiber_naturality hS p hcover a}⟩
    naturality f := Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun y ↦
      extendComponent_modification hS p hcover f.as.unop y }⟩

private lemma extendModification_eval :
    (componentFunctor bF bG S x).map (extendModification hS p hcover) = p := by
  refine IsPrestack.hom_ext (J.top_mem S) fun T g _ ↦ ?_
  have hg : g = hS.from T := hS.hom_ext _ _
  subst g
  -- Evaluation of the constructed modification is the glued component at x.
  change (G.map (hS.from T).op.toLoc).toFunctor.map (extendComponent hS p hcover x) = _
  rw [map_extendComponent hS p hcover x _ (Iso.refl _)]
  simp [localComponent]
  rfl

omit [∀ U : C, IsGroupoid (F.obj (.mk (op U)))]
  [∀ U : C, IsGroupoid (G.obj (.mk (op U)))] in
include hcover in
private lemma componentFunctor_map_injective {m n : X ⟶ Y}
    (h : (componentFunctor bF bG S x).map m = (componentFunctor bF bG S x).map n) : m = n := by
  apply ObjectProperty.hom_ext
  ext ⟨⟨U⟩⟩ : 2
  refine NatTrans.ext (funext fun y ↦ IsPrestack.hom_ext (hcover U y) fun T g hg ↦ ?_)
  let e := chartIso hS hg
  have hm := StrongTrans.map_app_comp_mapPullHom m.hom e.hom
  have hn := StrongTrans.map_app_comp_mapPullHom n.hom e.hom
  rw [componentFunctor_map, componentFunctor_map] at h
  rw [h] at hm
  exact (cancel_epi (X.obj.mapPullHom e.hom)).1 (hm.symm.trans hn)

/-- Evaluation at an object over a terminal site object is fully faithful for band-preserving
transformations if every object is locally isomorphic to a restriction of that object. -/
def componentFunctorFullyFaithfulOfIsomCover :
    (componentFunctor bF bG S x).FullyFaithful where
  preimage := fun p ↦ extendModification hS p hcover
  map_preimage := fun p ↦ extendModification_eval hS p hcover
  preimage_map := fun m ↦ componentFunctor_map_injective hS hcover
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
  map_extendComponent hS p hcover y g e

end LocallyConnected

variable [∀ U : C, IsGroupoid (G.obj (.mk (op U)))] [G.IsPrestack J]

/-- For a gerbe with an object over a terminal site object, evaluation at that object is fully
faithful on the category of band-preserving transformations into a banded prestack in groupoids. -/
abbrev componentFunctorFullyFaithful [F.IsGerbe J] :
    (componentFunctor bF bG S x).FullyFaithful :=
  componentFunctorFullyFaithfulOfIsomCover hS fun _ _ ↦ GerbeLocalCovers.isomCover_mem _ _

end CategoryTheory.Pseudofunctor.BandedMorphism
