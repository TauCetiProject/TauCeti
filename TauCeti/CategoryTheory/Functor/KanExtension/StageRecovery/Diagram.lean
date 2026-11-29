/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.CategoryTheory.Functor.KanExtension.StageRecovery.Basic

/-!
# Recovering a presheaf from restrictions to stages

When the stage functors present all objects and morphisms of a category, a presheaf
is recovered by taking the colimit of the left Kan extensions of its restrictions.
We express the stage comparisons by natural isomorphisms.

This is the presheaf counterpart of [Stacks Project, Lemma 7.18.5](https://stacks.math.columbia.edu/tag/0EXJ).
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

variable {I C A : Type*} [Category* I] [Category* C] [Category* A]
variable {D : I → Type*} [∀ i, Category (D i)]
variable (u : ∀ i, D i ⥤ C)
variable (T : ∀ ⦃i j : I⦄, (i ⟶ j) → D i ⥤ D j)
variable (e : ∀ ⦃i j : I⦄ (a : i ⟶ j), T a ⋙ u j ≅ u i)

section MorphismDescent

variable (compIso : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k), T (a ≫ b) ≅ T a ⋙ T b)
variable (hComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k), e (a ≫ b) =
    isoWhiskerRight (compIso a b) (u k) ≪≫ associator (T a) (T b) (u k) ≪≫
      isoWhiskerLeft (T a) (e b) ≪≫ e a)

include hComp in
/-- If morphisms between objects presented at a single stage can be lifted to a later stage,
then morphisms between presentations at different stages can be lifted to a common later stage. -/
theorem exists_mixedStageHom_of_sameStageHom [IsFilteredOrEmpty I]
    (same : ∀ (i : I) (V W : D i) (f : (u i).obj V ⟶ (u i).obj W),
      ∃ (j : I) (a : i ⟶ j) (g : (T a).obj V ⟶ (T a).obj W),
        (u j).map g ≫ (e a).hom.app W = (e a).hom.app V ≫ f)
    {i j : I} (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W) :
    ∃ (k : I) (a : i ⟶ k) (b : j ⟶ k) (g : (T a).obj V ⟶ (T b).obj W),
      (u k).map g ≫ (e b).hom.app W = (e a).hom.app V ≫ f := by
  obtain ⟨k, a, b, _⟩ := IsFilteredOrEmpty.cocone_objs i j
  let V' := (T a).obj V
  let W' := (T b).obj W
  let eV := (e a).app V
  let eW := (e b).app W
  let f' : (u k).obj V' ⟶ (u k).obj W' :=
    eV.hom ≫ f ≫ eW.inv
  obtain ⟨l, d, g, hg⟩ := same k V' W' f'
  let dV := (compIso a d).app V
  let dW := (compIso b d).app W
  refine ⟨l, a ≫ d, b ≫ d, dV.hom ≫ g ≫ dW.inv, ?_⟩
  have hc {i' : I} (p : i' ⟶ k) (U : D i') :
      (e (p ≫ d)).hom.app U =
        (u l).map ((compIso p d).hom.app U) ≫
          (e d).hom.app ((T p).obj U) ≫
            (e p).hom.app U := by
    rw [hComp p d]
    simp
  rw [hc b W, hc a V]
  -- V' and W' are the transported objects; dV and dW are the composition
  -- components, and eV and eW are the comparisons with the cone point.
  change (u l).map (dV.hom ≫ g ≫ dW.inv) ≫
    (u l).map dW.hom ≫ (e d).hom.app W' ≫ eW.hom =
    ((u l).map dV.hom ≫
      (e d).hom.app V' ≫ eV.hom) ≫ f
  have hW := ((u l).mapIso dW).inv_hom_id
  -- The hom and inverse of the image isomorphism are the images of dW.hom and dW.inv.
  change (u l).map dW.inv ≫ (u l).map dW.hom = 𝟙 _ at hW
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hW]
  rw [reassoc_of% hg]
  simp only [f', Category.assoc, Iso.inv_hom_id]
  exact congrArg (fun k ↦ (u l).map dV.hom ≫
    (e d).hom.app V' ≫ eV.hom ≫ k) (Category.comp_id f)

end MorphismDescent

section VaryingPresheaves

variable (P : ∀ i, D i ⥤ A)
variable (p : ∀ ⦃i j : I⦄ (a : i ⟶ j), P i ⟶ T a ⋙ P j)

/-- Transport a Kan-extension unit across a change of stage. -/
def varyingStageMap {Q : C ⥤ A} {i j : I} (a : i ⟶ j)
    (ξ : P j ⟶ u j ⋙ Q) : P i ⟶ u i ⋙ Q :=
  p a ≫ whiskerLeft (T a) ξ ≫ (associator _ _ _).inv ≫ whiskerRight (e a).hom Q

/-- On a stage object, transport applies the presheaf transition, the given unit, and then the
comparison in the target. -/
@[reassoc]
theorem varyingStageMap_app {Q : C ⥤ A} {i j : I} (a : i ⟶ j)
    (ξ : P j ⟶ u j ⋙ Q) (X : D i) :
    (varyingStageMap u T e P p a ξ).app X =
      (p a).app X ≫ ξ.app ((T a).obj X) ≫ Q.map ((e a).hom.app X) := by
  simp [varyingStageMap]

/-- Transport commutes with postcomposing the target of a unit. -/
theorem varyingStageMap_natural {Q R : C ⥤ A} {i j : I} (a : i ⟶ j)
    (ξ : P j ⟶ u j ⋙ Q) (μ : Q ⟶ R) :
    varyingStageMap u T e P p a (ξ ≫ whiskerLeft (u j) μ) =
      varyingStageMap u T e P p a ξ ≫ whiskerLeft (u i) μ := by
  apply NatTrans.ext
  funext X
  simp only [varyingStageMap_app, NatTrans.comp_app, whiskerLeft_app, Category.assoc,
    μ.naturality]

variable (idIso : ∀ i : I, T (𝟙 i) ≅ 𝟭 (D i))
variable (compIso : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k), T (a ≫ b) ≅ T a ⋙ T b)
variable
  (hId : ∀ i : I, e (𝟙 i) =
    isoWhiskerRight (idIso i) (u i) ≪≫ (u i).leftUnitor)
  (hComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k), e (a ≫ b) =
    isoWhiskerRight (compIso a b) (u k) ≪≫ associator (T a) (T b) (u k) ≪≫
      isoWhiskerLeft (T a) (e b) ≪≫ e a)
  (hPId : ∀ (i : I) (X : D i), (p (𝟙 i)).app X ≫ (P i).map ((idIso i).hom.app X) = 𝟙 _)
  (hPComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k) (X : D i),
    (p (a ≫ b)).app X ≫ (P k).map ((compIso a b).hom.app X) =
      (p a).app X ≫ (p b).app ((T a).obj X))

include hId hPId in
/-- Transport across an identity stage map is the identity. -/
theorem varyingStageMap_id {Q : C ⥤ A} {i : I} (ξ : P i ⟶ u i ⋙ Q) :
    varyingStageMap u T e P p (𝟙 i) ξ = ξ := by
  apply NatTrans.ext
  funext X
  have he : (e (𝟙 i)).hom.app X = (u i).map ((idIso i).hom.app X) := by
    rw [hId i]
    simp
  have hn := ξ.naturality ((idIso i).hom.app X)
  -- Expand the map of u i ⋙ Q and the object of the identity functor in naturality.
  change (P i).map ((idIso i).hom.app X) ≫ ξ.app X =
    ξ.app ((T (𝟙 i)).obj X) ≫ Q.map ((u i).map ((idIso i).hom.app X)) at hn
  rw [varyingStageMap_app, he, ← hn, ← Category.assoc, hPId]
  exact Category.id_comp _

include hComp hPComp in
/-- Transport across a composite stage map is the successive transport. -/
theorem varyingStageMap_comp {Q : C ⥤ A} {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (ξ : P k ⟶ u k ⋙ Q) :
    varyingStageMap u T e P p (a ≫ b) ξ =
      varyingStageMap u T e P p a (varyingStageMap u T e P p b ξ) := by
  apply NatTrans.ext
  funext X
  have he : (e (a ≫ b)).hom.app X =
      (u k).map ((compIso a b).hom.app X) ≫ (e b).hom.app ((T a).obj X) ≫
        (e a).hom.app X := by
    rw [hComp a b]
    simp
  have hn := ξ.naturality ((compIso a b).hom.app X)
  -- Expand the composite functor maps and objects in the naturality equation.
  change (P k).map ((compIso a b).hom.app X) ≫ ξ.app ((T b).obj ((T a).obj X)) =
    ξ.app ((T (a ≫ b)).obj X) ≫ Q.map ((u k).map ((compIso a b).hom.app X)) at hn
  simp only [varyingStageMap_app, he, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hn, ← Category.assoc ((p (a ≫ b)).app X), hPComp, Category.assoc]

variable (L : I → C ⥤ A) (η : ∀ i, P i ⟶ u i ⋙ L i)
variable [∀ i, (L i).IsLeftKanExtension (η i)]

/-- A coherent system of presheaves on varying stages induces a diagram of their
left Kan extensions on the common target site. -/
def varyingStageKanDiagram : I ⥤ C ⥤ A where
  obj := L
  map a := (L _).descOfIsLeftKanExtension (η _) (L _) (varyingStageMap u T e P p a (η _))
  map_id i := by
    apply (L i).hom_ext_of_isLeftKanExtension (η i)
    rw [descOfIsLeftKanExtension_fac, varyingStageMap_id u T e P p idIso hId hPId]
    simp
  map_comp {i j k} a b := by
    apply (L i).hom_ext_of_isLeftKanExtension (η i)
    rw [descOfIsLeftKanExtension_fac, varyingStageMap_comp u T e P p compIso hComp hPComp]
    rw [whiskerLeft_comp, ← Category.assoc, descOfIsLeftKanExtension_fac,
      ← varyingStageMap_natural, descOfIsLeftKanExtension_fac]

/-- The object at each stage is the supplied left Kan extension. -/
@[simp]
theorem varyingStageKanDiagram_obj (i : I) :
    (varyingStageKanDiagram u T e P p idIso compIso hId hComp hPId hPComp L η).obj i = L i := by
  unfold varyingStageKanDiagram
  rfl

/-- The transition between the left Kan extensions agrees with the given
transition of presheaves on the Kan extension generators. -/
@[reassoc]
theorem varyingStageKanDiagram_unit_map_app {i j : I} (a : i ⟶ j) (V : D i) :
    (η i).app V ≫ eqToHom (congrArg (fun F : C ⥤ A ↦ F.obj ((u i).obj V))
        (varyingStageKanDiagram_obj u T e P p idIso compIso hId hComp hPId hPComp L η i).symm) ≫
      ((varyingStageKanDiagram u T e P p idIso compIso hId hComp hPId hPComp L η).map a).app
        ((u i).obj V) ≫ eqToHom (congrArg (fun F : C ⥤ A ↦ F.obj ((u i).obj V))
          (varyingStageKanDiagram_obj u T e P p idIso compIso hId hComp hPId hPComp L η j)) =
    (p a).app V ≫ (η j).app ((T a).obj V) ≫ (L j).map ((e a).hom.app V) := by
  unfold varyingStageKanDiagram
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ((L i).descOfIsLeftKanExtension_fac_app (η i) (L j)
    (varyingStageMap u T e P p a (η j)) V).trans
    (varyingStageMap_app u T e P p a (η j) V)

end VaryingPresheaves

section Canonical

variable (P : C ⥤ A)
variable (L : I → C ⥤ A)
variable (η : ∀ i, u i ⋙ P ⟶ u i ⋙ L i)
variable [∀ i, (L i).IsLeftKanExtension (η i)]

private def stageRestrictionTransition {i j : I} (a : i ⟶ j) :
    u i ⋙ P ⟶ T a ⋙ (u j ⋙ P) :=
  whiskerRight (e a).inv P ≫ (associator _ _ _).hom

private lemma stageRestrictionTransition_app {i j : I} (a : i ⟶ j) (V : D i) :
    (stageRestrictionTransition u T e P a).app V = P.map ((e a).inv.app V) := by
  simp [stageRestrictionTransition]

variable (idIso : ∀ i : I, T (𝟙 i) ≅ 𝟭 (D i))
variable (compIso : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k), T (a ≫ b) ≅ T a ⋙ T b)
variable
  (hId : ∀ i : I, e (𝟙 i) =
    isoWhiskerRight (idIso i) (u i) ≪≫ (u i).leftUnitor)
  (hComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k), e (a ≫ b) =
    isoWhiskerRight (compIso a b) (u k) ≪≫ associator (T a) (T b) (u k) ≪≫
      isoWhiskerLeft (T a) (e b) ≪≫ e a)

include hId in
private lemma stageRestrictionTransition_id (i : I) (V : D i) :
    (stageRestrictionTransition u T e P (𝟙 i)).app V ≫
      (u i ⋙ P).map ((idIso i).hom.app V) = 𝟙 _ := by
  rw [stageRestrictionTransition_app, Functor.comp_map, hId i]
  simp only [Iso.trans_inv, NatTrans.comp_app, isoWhiskerRight_inv, whiskerRight_app,
    leftUnitor_inv_app, Category.id_comp]
  rw [← P.map_comp, ← (u i).map_comp, Iso.inv_hom_id_app, (u i).map_id]
  exact P.map_id _

include hComp in
private lemma stageRestrictionTransition_comp {i j k : I} (a : i ⟶ j) (b : j ⟶ k) (V : D i) :
    (stageRestrictionTransition u T e P (a ≫ b)).app V ≫
      (u k ⋙ P).map ((compIso a b).hom.app V) =
      (stageRestrictionTransition u T e P a).app V ≫
        (stageRestrictionTransition u T e P b).app ((T a).obj V) := by
  simp only [stageRestrictionTransition_app, Functor.comp_map, hComp a b, Iso.trans_inv,
    NatTrans.comp_app, isoWhiskerRight_inv, isoWhiskerLeft_inv, whiskerRight_app,
    whiskerLeft_app, associator_inv_app, Category.id_comp,
    Functor.map_comp, Category.assoc]
  rw [← P.map_comp, ← (u k).map_comp, Iso.inv_hom_id_app, (u k).map_id]
  exact congrArg (fun f ↦ P.map ((e a).inv.app V) ≫ P.map ((e b).inv.app ((T a).obj V)) ≫ f)
    (P.map_id _) |>.trans (by simp)

local notation "p" => (fun {_ _} a ↦ stageRestrictionTransition u T e P a)
local notation "stageMap" => varyingStageMap u T e (fun i ↦ u i ⋙ P) p

private lemma stageRestrictionMap_identity {i j : I} (a : i ⟶ j) :
    stageMap a (𝟙 (u j ⋙ P)) = 𝟙 (u i ⋙ P) := by
  ext V
  rw [varyingStageMap_app, stageRestrictionTransition_app]
  rw [NatTrans.id_app]
  -- The identity natural transformation is evaluated on the composite u j ⋙ P.
  change P.map ((e a).inv.app V) ≫ 𝟙 (P.obj ((u j).obj ((T a).obj V))) ≫
    P.map ((e a).hom.app V) = 𝟙 (P.obj ((u i).obj V))
  have h : 𝟙 (P.obj ((u j).obj ((T a).obj V))) ≫ P.map ((e a).hom.app V) =
      P.map ((e a).hom.app V) := Category.id_comp _
  rw [h, ← P.map_comp, Iso.inv_hom_id_app]
  exact P.map_id _

/-- The diagram of left Kan extensions of restrictions of a presheaf, with
transition maps induced by the stage comparison isomorphisms. -/
def stageRestrictionDiagram : I ⥤ C ⥤ A :=
  varyingStageKanDiagram u T e (fun i ↦ u i ⋙ P) p idIso compIso hId hComp
    (stageRestrictionTransition_id u T e P idIso hId)
    (fun {_ _ _} a b ↦ stageRestrictionTransition_comp u T e P compIso hComp a b) L η

local notation "S" => stageRestrictionDiagram u T e P L η idIso compIso hId hComp

/-- The object of the restriction diagram at a stage is the supplied Kan extension. -/
@[simp]
theorem stageRestrictionDiagram_obj (i : I) : (S).obj i = L i := by
  exact varyingStageKanDiagram_obj u T e (fun i ↦ u i ⋙ P) p idIso compIso hId hComp
    (stageRestrictionTransition_id u T e P idIso hId)
    (fun {_ _ _} a b ↦ stageRestrictionTransition_comp u T e P compIso hComp a b) L η i

/-- The canonical transition is determined on the unit by transport along the cone comparison. -/
@[reassoc]
theorem stageRestrictionDiagram_unit_map_app {i j : I} (a : i ⟶ j) (V : D i) :
    (η i).app V ≫ eqToHom (congrArg (fun F : C ⥤ A ↦ F.obj ((u i).obj V))
        (stageRestrictionDiagram_obj u T e P L η idIso compIso hId hComp i).symm) ≫
      ((S).map a).app ((u i).obj V) ≫ eqToHom (congrArg (fun F : C ⥤ A ↦ F.obj ((u i).obj V))
        (stageRestrictionDiagram_obj u T e P L η idIso compIso hId hComp j)) =
    P.map ((e a).inv.app V) ≫ (η j).app ((T a).obj V) ≫ (L j).map ((e a).hom.app V) := by
  unfold stageRestrictionDiagram
  rw [← stageRestrictionTransition_app u T e P]
  apply varyingStageKanDiagram_unit_map_app

/-- The presheaf receives a counit from the left Kan extension at every stage. -/
def stageRestrictionCocone : Cocone S where
  pt := P
  ι.app i := (L i).descOfIsLeftKanExtension (η i) P (𝟙 (u i ⋙ P))
  ι.naturality i j a := by
    apply (L i).hom_ext_of_isLeftKanExtension (η i)
    let m := (L i).descOfIsLeftKanExtension (η i) (L j) (stageMap a (η j))
    let εi := (L i).descOfIsLeftKanExtension (η i) P (𝟙 (u i ⋙ P))
    let εj := (L j).descOfIsLeftKanExtension (η j) P (𝟙 (u j ⋙ P))
    -- The diagram map is the Kan lift m, and the cocone legs are the counits εi and εj.
    -- The constant functor uses the identity of P as its transition.
    change η i ≫ whiskerLeft (u i) (m ≫ εj) = η i ≫ whiskerLeft (u i) (εi ≫ 𝟙 P)
    have hm : η i ≫ whiskerLeft (u i) m = stageMap a (η j) :=
      (L i).descOfIsLeftKanExtension_fac (η i) _ _
    have hi : η i ≫ whiskerLeft (u i) εi = 𝟙 (u i ⋙ P) :=
      (L i).descOfIsLeftKanExtension_fac (η i) _ _
    have hj : η j ≫ whiskerLeft (u j) εj = 𝟙 (u j ⋙ P) :=
      (L j).descOfIsLeftKanExtension_fac (η j) _ _
    rw [Category.comp_id, hi, whiskerLeft_comp, ← Category.assoc, hm,
      ← varyingStageMap_natural, hj, stageRestrictionMap_identity]

local notation "K" => stageRestrictionCocone u T e P L η idIso compIso hId hComp

/-- The vertex of the restriction cocone is the original presheaf. -/
@[simp]
theorem stageRestrictionCocone_pt : (K).pt = P := by
  unfold stageRestrictionCocone
  rfl

/-- On the unit, the counit of the canonical stage extension acts as the identity. -/
@[reassoc]
theorem stageRestrictionCocone_unit_ι_app (i : I) (V : D i) :
    (η i).app V ≫ eqToHom (congrArg (fun F : C ⥤ A ↦ F.obj ((u i).obj V))
        (stageRestrictionDiagram_obj u T e P L η idIso compIso hId hComp i).symm) ≫
      ((K).ι.app i).app ((u i).obj V) ≫ eqToHom (congrArg (fun F : C ⥤ A ↦ F.obj ((u i).obj V))
        (stageRestrictionCocone_pt u T e P L η idIso compIso hId hComp)) =
    𝟙 (P.obj ((u i).obj V)) := by
  unfold stageRestrictionCocone stageRestrictionDiagram varyingStageKanDiagram
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (L i).descOfIsLeftKanExtension_fac_app (η i) P (𝟙 (u i ⋙ P)) V

/-- The canonical counit cocone recovers the presheaf when objects descend to a
stage and morphisms descend to a common stage. -/
def isColimitStageRestrictionCocone
    (hObj : ∀ X : C, ∃ i, ∃ V : D i, Nonempty ((u i).obj V ≅ X))
    (hMor : ∀ ⦃i j : I⦄ (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W),
      ∃ (k : I) (a : i ⟶ k) (b : j ⟶ k) (g : (T a).obj V ⟶ (T b).obj W),
        (u k).map g ≫ (e b).hom.app W = (e a).hom.app V ≫ f) :
    IsColimit (stageRestrictionCocone u T e P L η idIso compIso hId hComp) := by
  have hKan : ∀ i : I, ((S).obj i).IsLeftKanExtension (η i) :=
    fun i ↦ inferInstanceAs ((L i).IsLeftKanExtension (η i))
  refine TauCeti.isColimitOfStageRestrictions u T e
    (stageRestrictionCocone u T e P L η idIso compIso hId hComp) η
    (hKan := hKan) ?_ ?_ hObj hMor
  · intro i V
    exact (L i).descOfIsLeftKanExtension_fac_app (η i) P (𝟙 (u i ⋙ P)) V
  · intro i j a V
    exact ((L i).descOfIsLeftKanExtension_fac_app (η i) (L j)
      (stageMap a (η j)) V).trans (by rw [varyingStageMap_app, stageRestrictionTransition_app]; rfl)

end Canonical

end TauCeti
