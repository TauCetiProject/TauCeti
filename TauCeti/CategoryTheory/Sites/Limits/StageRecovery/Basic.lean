/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Functor.KanExtension.StageRecovery

/-!
# Recovering a presheaf from restrictions to stages

When the stage functors present all objects and morphisms of a category, a presheaf
is recovered by taking the colimit of the left Kan extensions of its restrictions.
We express the stage comparisons by natural isomorphisms.

This is the presheaf counterpart of [Stacks Project, Lemma 7.18.5](https://stacks.math.columbia.edu/tag/0EXJ).
-/

public noncomputable section

namespace CategoryTheory.Limits

open CategoryTheory.Functor

variable {I C A : Type*} [Category* I] [Category* C] [Category* A]
variable {D : I → Type*} [∀ i, Category (D i)]
variable (u : ∀ i, D i ⥤ C)
variable (T : ∀ ⦃i j : I⦄, (i ⟶ j) → D i ⥤ D j)
variable (e : ∀ ⦃i j : I⦄ (a : i ⟶ j), T a ⋙ u j ≅ u i)

section Canonical

variable (P : C ⥤ A)
variable (L : I → C ⥤ A)
variable (η : ∀ i, u i ⋙ P ⟶ u i ⋙ L i)
variable [∀ i, (L i).IsLeftKanExtension (η i)]

private def stageTransfer {Q : C ⥤ A} {i j : I} (a : i ⟶ j)
    (φ : u j ⋙ P ⟶ u j ⋙ Q) : u i ⋙ P ⟶ u i ⋙ Q :=
  whiskerRight (e a).inv P ≫ (associator _ _ _).hom ≫ whiskerLeft (T a) φ ≫
    (associator _ _ _).inv ≫ whiskerRight (e a).hom Q

private lemma stageTransfer_app {Q : C ⥤ A} {i j : I} (a : i ⟶ j)
    (φ : u j ⋙ P ⟶ u j ⋙ Q) (X : D i) :
    (stageTransfer u T e P a φ).app X =
      P.map ((e a).inv.app X) ≫ φ.app ((T a).obj X) ≫ Q.map ((e a).hom.app X) := by
  simp [stageTransfer]

private lemma stageTransfer_natural {Q R : C ⥤ A} {i j : I} (a : i ⟶ j)
    (φ : u j ⋙ P ⟶ u j ⋙ Q) (μ : Q ⟶ R) :
    stageTransfer u T e P a (φ ≫ whiskerLeft (u j) μ) =
      stageTransfer u T e P a φ ≫ whiskerLeft (u i) μ := by
  apply NatTrans.ext
  funext X
  simp only [stageTransfer_app, NatTrans.comp_app, whiskerLeft_app, Category.assoc,
    μ.naturality]

private lemma stageTransfer_identity {i j : I} (a : i ⟶ j) :
    stageTransfer u T e P a (𝟙 (u j ⋙ P)) = 𝟙 (u i ⋙ P) := by
  apply NatTrans.ext
  funext X
  rw [stageTransfer_app]
  change P.map ((e a).inv.app X) ≫ 𝟙 (P.obj ((u j).obj ((T a).obj X))) ≫
    P.map ((e a).hom.app X) = 𝟙 (P.obj ((u i).obj X))
  have h : 𝟙 (P.obj ((u j).obj ((T a).obj X))) ≫ P.map ((e a).hom.app X) =
      P.map ((e a).hom.app X) := Category.id_comp _
  rw [h, ← Functor.map_comp, Iso.inv_hom_id_app]
  exact P.map_id _

variable (idIso : ∀ i : I, T (𝟙 i) ≅ 𝟭 (D i))
variable (compIso : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k), T (a ≫ b) ≅ T a ⋙ T b)
variable
  (hId : ∀ i : I, e (𝟙 i) =
    isoWhiskerRight (idIso i) (u i) ≪≫ (u i).leftUnitor)
  (hComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k), e (a ≫ b) =
    isoWhiskerRight (compIso a b) (u k) ≪≫ associator (T a) (T b) (u k) ≪≫
      isoWhiskerLeft (T a) (e b) ≪≫ e a)

include hId in
private lemma stageTransfer_id {Q : C ⥤ A} {i : I} (φ : u i ⋙ P ⟶ u i ⋙ Q) :
    stageTransfer u T e P (𝟙 i) φ = φ := by
  apply NatTrans.ext
  funext X
  rw [stageTransfer_app, hId i]
  simp only [Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app,
    leftUnitor_hom_app, leftUnitor_inv_app, isoWhiskerRight_hom, isoWhiskerRight_inv,
    whiskerRight_app, Category.id_comp]
  have hQ : (u i).map ((idIso i).hom.app X) ≫ 𝟙 ((u i).obj X) =
      (u i).map ((idIso i).hom.app X) := Category.comp_id _
  rw [hQ]
  have hn := φ.naturality ((idIso i).hom.app X)
  change P.map ((u i).map ((idIso i).hom.app X)) ≫ φ.app X =
    φ.app ((T (𝟙 i)).obj X) ≫ Q.map ((u i).map ((idIso i).hom.app X)) at hn
  rw [← hn, ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    Functor.map_id]
  change P.map (𝟙 ((u i).obj X)) ≫ φ.app X = φ.app X
  rw [Functor.map_id]
  exact Category.id_comp _

include hComp in
private lemma stageTransfer_comp {Q : C ⥤ A} {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (φ : u k ⋙ P ⟶ u k ⋙ Q) :
    stageTransfer u T e P (a ≫ b) φ =
      stageTransfer u T e P a (stageTransfer u T e P b φ) := by
  apply NatTrans.ext
  funext X
  simp only [stageTransfer_app, hComp a b, Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, isoWhiskerRight_inv, isoWhiskerLeft_hom, isoWhiskerLeft_inv,
    associator_hom_app, associator_inv_app, whiskerRight_app, whiskerLeft_app,
    Category.id_comp, Functor.map_comp, Category.assoc]
  have hn := φ.naturality ((compIso a b).hom.app X)
  change P.map ((u k).map ((compIso a b).hom.app X)) ≫ φ.app ((T b).obj ((T a).obj X)) =
    φ.app ((T (a ≫ b)).obj X) ≫ Q.map ((u k).map ((compIso a b).hom.app X)) at hn
  rw [← reassoc_of% hn]
  have hi : P.map ((u k).map ((compIso a b).inv.app X)) ≫
      P.map ((u k).map ((compIso a b).hom.app X)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id, Functor.map_id]
  rw [reassoc_of% hi]

/-- The diagram of left Kan extensions of restrictions of a presheaf, with
transition maps induced by the stage comparison isomorphisms. -/
def stageRestrictionDiagram : I ⥤ C ⥤ A where
  obj := L
  map a := (L _).descOfIsLeftKanExtension (η _) (L _) (stageTransfer u T e P a (η _))
  map_id i := by
    apply (L i).hom_ext_of_isLeftKanExtension (η i)
    rw [descOfIsLeftKanExtension_fac, stageTransfer_id u T e P idIso hId]
    simp
  map_comp {i j k} a b := by
    apply (L i).hom_ext_of_isLeftKanExtension (η i)
    rw [descOfIsLeftKanExtension_fac, stageTransfer_comp u T e P compIso hComp]
    rw [whiskerLeft_comp, ← Category.assoc, descOfIsLeftKanExtension_fac,
      ← stageTransfer_natural, descOfIsLeftKanExtension_fac]

local notation "S" => stageRestrictionDiagram u T e P L η idIso compIso hId hComp

/-- The presheaf receives a counit from the left Kan extension at every stage. -/
def stageRestrictionCocone : Cocone S where
  pt := P
  ι.app i := (L i).descOfIsLeftKanExtension (η i) P (𝟙 (u i ⋙ P))
  ι.naturality i j a := by
    apply (L i).hom_ext_of_isLeftKanExtension (η i)
    let m := (L i).descOfIsLeftKanExtension (η i) (L j) (stageTransfer u T e P a (η j))
    let εi := (L i).descOfIsLeftKanExtension (η i) P (𝟙 (u i ⋙ P))
    let εj := (L j).descOfIsLeftKanExtension (η j) P (𝟙 (u j ⋙ P))
    change η i ≫ whiskerLeft (u i) (m ≫ εj) = η i ≫ whiskerLeft (u i) (εi ≫ 𝟙 P)
    have hm : η i ≫ whiskerLeft (u i) m = stageTransfer u T e P a (η j) :=
      (L i).descOfIsLeftKanExtension_fac (η i) _ _
    have hi : η i ≫ whiskerLeft (u i) εi = 𝟙 (u i ⋙ P) :=
      (L i).descOfIsLeftKanExtension_fac (η i) _ _
    have hj : η j ≫ whiskerLeft (u j) εj = 𝟙 (u j ⋙ P) :=
      (L j).descOfIsLeftKanExtension_fac (η j) _ _
    rw [Category.comp_id, hi, whiskerLeft_comp, ← Category.assoc, hm,
      ← stageTransfer_natural, hj, stageTransfer_identity]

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
      (stageTransfer u T e P a (η j)) V).trans (stageTransfer_app u T e P a (η j) V)

end Canonical

section VaryingPresheaves

variable (P : ∀ i, D i ⥤ A)
variable (p : ∀ ⦃i j : I⦄ (a : i ⟶ j), P i ⟶ T a ⋙ P j)

/-- Transport a Kan-extension unit across a change of stage. -/
def varyingStageMap {Q : C ⥤ A} {i j : I} (a : i ⟶ j)
    (ξ : P j ⟶ u j ⋙ Q) : P i ⟶ u i ⋙ Q :=
  p a ≫ whiskerLeft (T a) ξ ≫ (associator _ _ _).inv ≫ whiskerRight (e a).hom Q

private lemma varyingStageMap_app {Q : C ⥤ A} {i j : I} (a : i ⟶ j)
    (ξ : P j ⟶ u j ⋙ Q) (X : D i) :
    (varyingStageMap u T e P p a ξ).app X =
      (p a).app X ≫ ξ.app ((T a).obj X) ≫ Q.map ((e a).hom.app X) := by
  simp [varyingStageMap]

private lemma varyingStageMap_natural {Q R : C ⥤ A} {i j : I} (a : i ⟶ j)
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
private lemma varyingStageMap_id {Q : C ⥤ A} {i : I} (ξ : P i ⟶ u i ⋙ Q) :
    varyingStageMap u T e P p (𝟙 i) ξ = ξ := by
  apply NatTrans.ext
  funext X
  have he : (e (𝟙 i)).hom.app X = (u i).map ((idIso i).hom.app X) := by
    rw [hId i]
    simp
  have hn := ξ.naturality ((idIso i).hom.app X)
  change (P i).map ((idIso i).hom.app X) ≫ ξ.app X =
    ξ.app ((T (𝟙 i)).obj X) ≫ Q.map ((u i).map ((idIso i).hom.app X)) at hn
  rw [varyingStageMap_app, he, ← hn, ← Category.assoc, hPId]
  exact Category.id_comp _

include hComp hPComp in
private lemma varyingStageMap_comp {Q : C ⥤ A} {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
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
  change (P k).map ((compIso a b).hom.app X) ≫ ξ.app ((T b).obj ((T a).obj X)) =
    ξ.app ((T (a ≫ b)).obj X) ≫ Q.map ((u k).map ((compIso a b).hom.app X)) at hn
  simp only [varyingStageMap_app, he, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hn, ← Category.assoc ((p (a ≫ b)).app X), hPComp, Category.assoc]

variable (L : I → C ⥤ A) (η : ∀ i, P i ⟶ u i ⋙ L i)
variable [∀ i, (L i).IsLeftKanExtension (η i)]

/-- A coherent system of presheaves on varying stages induces a diagram of their
left Kan extensions on the common target site. -/
@[expose]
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

/-- The transition between the left Kan extensions agrees with the given
transition of presheaves on the Kan extension generators. -/
@[reassoc]
theorem varyingStageKanDiagram_unit_map_app {i j : I} (a : i ⟶ j) (V : D i) :
    (η i).app V ≫
      ((varyingStageKanDiagram u T e P p idIso compIso hId hComp hPId hPComp L η).map a).app
        ((u i).obj V) =
    (p a).app V ≫ (η j).app ((T a).obj V) ≫ (L j).map ((e a).hom.app V) := by
  unfold varyingStageKanDiagram
  exact ((L i).descOfIsLeftKanExtension_fac_app (η i) (L j)
    (varyingStageMap u T e P p a (η j)) V).trans
    (varyingStageMap_app u T e P p a (η j) V)

end VaryingPresheaves

end CategoryTheory.Limits
