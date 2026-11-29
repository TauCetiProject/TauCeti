/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Functor.KanExtension.StageRecovery.Diagram
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Presheaf recovery along a pseudofunctor

A cocone in the base of a category-valued pseudofunctor gives a coherent family of
stage restriction functors. The comparison isomorphisms assemble the stage
Kan extensions into the counit diagram used for recovery of presheaves.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

universe v u

variable {B I : Type*} [Category B] [Category I]
variable (F : LocallyDiscrete B ⥤ᵖ Cat.{v, u}) {D : I ⥤ B} (c : Cocone D)

/-- The presheaf-domain functor from a stage to the cone point. -/
abbrev stageRestriction (i : I) :
    (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ (F.obj (.mk c.pt))ᵒᵖ :=
  (F.map (c.ι.app i).toLoc).toFunctor.op

/-- The presheaf-domain functor along a stage arrow. -/
abbrev stageTransition {i j : I} (a : i ⟶ j) :
    (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ (F.obj (.mk (D.obj j)))ᵒᵖ :=
  (F.map (D.map a).toLoc).toFunctor.op

/-- The comparison of a stage transition followed by a cone leg with the direct cone leg. -/
abbrev stageComparison {i j : I} (a : i ⟶ j) :
    F.stageTransition (D := D) a ⋙ F.stageRestriction c j ≅ F.stageRestriction c i :=
  NatIso.op (Cat.Hom.toNatIso
    (F.mapComp' (D.map a).toLoc (c.ι.app j).toLoc (c.ι.app i).toLoc
      (congrArg Quiver.Hom.toLoc (c.w a))))

/-- The identity comparison for the presheaf-domain transition. -/
abbrev stageIdentityIso (i : I) :
    F.stageTransition (D := D) (𝟙 i) ≅ 𝟭 (F.obj (.mk (D.obj i)))ᵒᵖ :=
  (NatIso.op (Cat.Hom.toNatIso
    (F.mapId' (D.map (𝟙 i)).toLoc (congrArg Quiver.Hom.toLoc (D.map_id i))))).symm

/-- The composition comparison for presheaf-domain transitions. -/
abbrev stageCompositionIso {i j k : I} (a : i ⟶ j) (b : j ⟶ k) :
    F.stageTransition (D := D) (a ≫ b) ≅ F.stageTransition a ⋙ F.stageTransition b :=
  (NatIso.op (Cat.Hom.toNatIso
    (F.mapComp' (D.map a).toLoc (D.map b).toLoc (D.map (a ≫ b)).toLoc
      (congrArg Quiver.Hom.toLoc (D.map_comp a b).symm)))).symm

/-- The cone comparison on opposite objects is the hom of the underlying map-composition
comparison. -/
theorem stageComparison_hom_app_unop {i j : I} (a : i ⟶ j)
    (V : (F.obj (.mk (D.obj i)))ᵒᵖ) :
    ((F.stageComparison c a).hom.app V).unop =
      (Cat.Hom.toNatIso (F.mapComp' (D.map a).toLoc (c.ι.app j).toLoc (c.ι.app i).toLoc
        (congrArg Quiver.Hom.toLoc (c.w a)))).hom.app V.unop := rfl

/-- The cone comparison is compatible with identity transitions. -/
lemma stageComparison_id (i : I) :
    F.stageComparison c (𝟙 i) =
      isoWhiskerRight (F.stageIdentityIso (D := D) i) (F.stageRestriction c i) ≪≫
        (F.stageRestriction c i).leftUnitor := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Quiver.Hom.unop_inj
  simp only [Iso.trans_hom, NatTrans.comp_app, isoWhiskerRight_hom, whiskerRight_app,
    leftUnitor_hom_app, unop_comp]
  let E := Cat.Hom.toNatIso
    (F.mapComp' (D.map (𝟙 i)).toLoc (c.ι.app i).toLoc (c.ι.app i).toLoc
      (congrArg Quiver.Hom.toLoc (c.w (𝟙 i))))
  let M := Cat.Hom.toNatIso
    (F.mapId' (D.map (𝟙 i)).toLoc (congrArg Quiver.Hom.toLoc (D.map_id i)))
  let L := (F.map (c.ι.app i).toLoc).toFunctor
  have h : E.hom.app X.unop ≫ L.map (M.hom.app X.unop) = 𝟙 _ :=
    F.mapComp'_hom_app_comp_map_mapId'_hom_app (D.map (𝟙 i)).toLoc
      (congrArg Quiver.Hom.toLoc (D.map_id i)) (c.ι.app i).toLoc
      (congrArg Quiver.Hom.toLoc (c.w (𝟙 i))) X.unop
  have hid := (Iso.comp_hom_eq_id (L.mapIso (M.app X.unop))).mp h
  exact hid.trans (Category.id_comp _).symm

/-- The cone comparison is compatible with composition of transitions. -/
lemma stageComparison_comp {i j k : I} (a : i ⟶ j) (b : j ⟶ k) :
    F.stageComparison c (a ≫ b) =
      isoWhiskerRight (F.stageCompositionIso a b) (F.stageRestriction c k) ≪≫
        associator _ _ _ ≪≫ isoWhiskerLeft (F.stageTransition a) (F.stageComparison c b) ≪≫
          F.stageComparison c a := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Quiver.Hom.unop_inj
  simp only [Iso.trans_hom, NatTrans.comp_app, isoWhiskerRight_hom, isoWhiskerLeft_hom,
    whiskerRight_app, whiskerLeft_app, associator_hom_app, unop_comp,
    Category.id_comp, Category.assoc]
  let comp := Cat.Hom.toNatIso (F.mapComp' (D.map a).toLoc (D.map b).toLoc
    (D.map (a ≫ b)).toLoc (congrArg Quiver.Hom.toLoc (D.map_comp a b).symm))
  let C := (F.map (c.ι.app k).toLoc).toFunctor
  have h := F.mapComp'_hom_app_comp_map_mapComp'_hom_app
    (D.map a).toLoc (D.map b).toLoc (c.ι.app k).toLoc (D.map (a ≫ b)).toLoc
    (c.ι.app j).toLoc (c.ι.app i).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_comp a b).symm)
    (congrArg Quiver.Hom.toLoc (c.w b))
    (congrArg Quiver.Hom.toLoc (c.w (a ≫ b)))
    (congrArg Quiver.Hom.toLoc (c.w a)) X.unop
  -- These unop components are the underlying comparison components, in the order
  -- stated by stageComparison_hom_app_unop. C and comp name their common target data.
  change ((F.stageComparison c (a ≫ b)).hom.app X).unop ≫
      C.map (comp.hom.app X.unop) =
    ((F.stageComparison c a).hom.app X).unop ≫
      ((F.stageComparison c b).hom.app ((F.stageTransition a).obj X)).unop at h
  have hcomp : C.map (comp.hom.app X.unop) ≫ C.map (comp.inv.app X.unop) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  have hh := congrArg (· ≫ C.map (comp.inv.app X.unop)) h
  rw [Category.assoc, hcomp] at hh
  exact (Category.comp_id _).symm.trans (hh.trans (Category.assoc _ _ _))


/-- For a filtered stage category, descent of morphisms between two objects presented at
the same stage implies descent of morphisms between arbitrary stage presentations. -/
theorem exists_mixedStageHom_of_sameStageHom [IsFilteredOrEmpty I]
    (same : ∀ (i : I) (V W : (F.obj (.mk (D.obj i)))ᵒᵖ)
        (f : (F.stageRestriction c i).obj V ⟶ (F.stageRestriction c i).obj W),
      ∃ (j : I) (a : i ⟶ j) (g : (F.stageTransition a).obj V ⟶ (F.stageTransition a).obj W),
        (F.stageRestriction c j).map g ≫ (F.stageComparison c a).hom.app W =
          (F.stageComparison c a).hom.app V ≫ f)
    {i j : I} (V : (F.obj (.mk (D.obj i)))ᵒᵖ) (W : (F.obj (.mk (D.obj j)))ᵒᵖ)
    (f : (F.stageRestriction c i).obj V ⟶ (F.stageRestriction c j).obj W) :
    ∃ (k : I) (a : i ⟶ k) (b : j ⟶ k)
      (g : (F.stageTransition a).obj V ⟶ (F.stageTransition b).obj W),
      (F.stageRestriction c k).map g ≫ (F.stageComparison c b).hom.app W =
        (F.stageComparison c a).hom.app V ≫ f := by
  obtain ⟨k, a, b, _⟩ := IsFilteredOrEmpty.cocone_objs i j
  let V' := (F.stageTransition a).obj V
  let W' := (F.stageTransition b).obj W
  let eV := (F.stageComparison c a).app V
  let eW := (F.stageComparison c b).app W
  let f' : (F.stageRestriction c k).obj V' ⟶ (F.stageRestriction c k).obj W' :=
    eV.hom ≫ f ≫ eW.inv
  obtain ⟨l, d, g, hg⟩ := same k V' W' f'
  let dV := (F.stageCompositionIso a d).app V
  let dW := (F.stageCompositionIso b d).app W
  refine ⟨l, a ≫ d, b ≫ d, dV.hom ≫ g ≫ dW.inv, ?_⟩
  have hc {i' : I} (p : i' ⟶ k) (U : (F.obj (.mk (D.obj i')))ᵒᵖ) :
      (F.stageComparison c (p ≫ d)).hom.app U =
        (F.stageRestriction c l).map ((F.stageCompositionIso p d).hom.app U) ≫
          (F.stageComparison c d).hom.app ((F.stageTransition p).obj U) ≫
            (F.stageComparison c p).hom.app U := by
    rw [stageComparison_comp]
    simp
  rw [hc b W, hc a V]
  -- V' and W' are the transported objects; dV and dW are the composition
  -- components, and eV and eW are the comparisons with the cone point.
  change (F.stageRestriction c l).map (dV.hom ≫ g ≫ dW.inv) ≫
    (F.stageRestriction c l).map dW.hom ≫ (F.stageComparison c d).hom.app W' ≫ eW.hom =
    ((F.stageRestriction c l).map dV.hom ≫
      (F.stageComparison c d).hom.app V' ≫ eV.hom) ≫ f
  have hW := ((F.stageRestriction c l).mapIso dW).inv_hom_id
  -- The hom and inverse of the image isomorphism are the images of dW.hom and dW.inv.
  change (F.stageRestriction c l).map dW.inv ≫ (F.stageRestriction c l).map dW.hom = 𝟙 _ at hW
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hW]
  rw [reassoc_of% hg]
  simp only [f', Category.assoc, Iso.inv_hom_id]
  exact congrArg (fun k ↦ (F.stageRestriction c l).map dV.hom ≫
    (F.stageComparison c d).hom.app V' ≫ eV.hom ≫ k) (Category.comp_id f)

variable {A : Type*} [Category A]
variable (P : (F.obj (.mk c.pt))ᵒᵖ ⥤ A)
variable (L : I → (F.obj (.mk c.pt))ᵒᵖ ⥤ A)
variable (η : ∀ i, F.stageRestriction c i ⋙ P ⟶ F.stageRestriction c i ⋙ L i)
variable [∀ i, (L i).IsLeftKanExtension (η i)]

/-- Stage extensions form a diagram using the cocone's comparison isomorphisms. -/
def stageRestrictionKanDiagram : I ⥤ (F.obj (.mk c.pt))ᵒᵖ ⥤ A :=
  TauCeti.stageRestrictionDiagram (F.stageRestriction c) (fun {_ _} a ↦ F.stageTransition a)
    (fun {_ _} a ↦ F.stageComparison c a) P L η
    (F.stageIdentityIso (D := D)) (fun {_ _ _} a b ↦ F.stageCompositionIso a b)
    (F.stageComparison_id c) (fun {_ _ _} a b ↦ F.stageComparison_comp c a b)

/-- The presheaf at the cone point receives the counit from each left Kan extension. -/
def stageRestrictionKanCocone : Cocone (F.stageRestrictionKanDiagram c P L η) :=
  TauCeti.stageRestrictionCocone (F.stageRestriction c) (fun {_ _} a ↦ F.stageTransition a)
    (fun {_ _} a ↦ F.stageComparison c a) P L η
    (F.stageIdentityIso (D := D)) (fun {_ _ _} a b ↦ F.stageCompositionIso a b)
    (F.stageComparison_id c) (fun {_ _ _} a b ↦ F.stageComparison_comp c a b)

local notation "Kdiagram" => F.stageRestrictionKanDiagram c P L η
local notation "Kcocone" => F.stageRestrictionKanCocone c P L η

/-- The object at a stage is its supplied left Kan extension. -/
@[simp]
theorem stageRestrictionKanDiagram_obj (i : I) : (Kdiagram).obj i = L i := by
  unfold stageRestrictionKanDiagram
  apply TauCeti.stageRestrictionDiagram_obj

/-- The vertex of the canonical counit cocone is the presheaf at the cone point. -/
@[simp]
theorem stageRestrictionKanCocone_pt : (Kcocone).pt = P := by
  unfold stageRestrictionKanCocone
  apply TauCeti.stageRestrictionCocone_pt

/-- The canonical transition is determined on the units by the cone comparison. -/
@[reassoc]
theorem stageRestrictionKanDiagram_unit_map_app {i j : I} (a : i ⟶ j)
    (V : (F.obj (.mk (D.obj i)))ᵒᵖ) :
    (η i).app V ≫ eqToHom (congrArg (fun G ↦ G.obj ((F.stageRestriction c i).obj V))
        (F.stageRestrictionKanDiagram_obj c P L η i).symm) ≫
      ((Kdiagram).map a).app ((F.stageRestriction c i).obj V) ≫
      eqToHom (congrArg (fun G ↦ G.obj ((F.stageRestriction c i).obj V))
        (F.stageRestrictionKanDiagram_obj c P L η j)) =
    P.map ((F.stageComparison c a).inv.app V) ≫ (η j).app ((F.stageTransition a).obj V) ≫
      (L j).map ((F.stageComparison c a).hom.app V) := by
  unfold stageRestrictionKanDiagram
  apply TauCeti.stageRestrictionDiagram_unit_map_app

/-- The counit of the canonical stage extension is the identity on its unit. -/
@[reassoc]
theorem stageRestrictionKanCocone_unit_ι_app (i : I)
    (V : (F.obj (.mk (D.obj i)))ᵒᵖ) :
    (η i).app V ≫ eqToHom (congrArg (fun G ↦ G.obj ((F.stageRestriction c i).obj V))
        (F.stageRestrictionKanDiagram_obj c P L η i).symm) ≫
      ((Kcocone).ι.app i).app ((F.stageRestriction c i).obj V) ≫
      eqToHom (congrArg (fun G ↦ G.obj ((F.stageRestriction c i).obj V))
        (F.stageRestrictionKanCocone_pt c P L η)) =
    𝟙 (P.obj ((F.stageRestriction c i).obj V)) := by
  unfold stageRestrictionKanCocone
  apply TauCeti.stageRestrictionCocone_unit_ι_app

/-- The counit cocone for a pseudofunctorial diagram recovers the original presheaf
if objects and morphisms have stage presentations. -/
def isColimitStageRestrictionKanCocone
    (hObj : ∀ X : (F.obj (.mk c.pt))ᵒᵖ,
      ∃ (i : I) (V : (F.obj (.mk (D.obj i)))ᵒᵖ),
        Nonempty ((F.stageRestriction c i).obj V ≅ X))
    (hMor : ∀ ⦃i j : I⦄ (V : (F.obj (.mk (D.obj i)))ᵒᵖ)
      (W : (F.obj (.mk (D.obj j)))ᵒᵖ)
      (f : (F.stageRestriction c i).obj V ⟶ (F.stageRestriction c j).obj W),
      ∃ (k : I) (a : i ⟶ k) (b : j ⟶ k)
        (g : (F.stageTransition a).obj V ⟶ (F.stageTransition b).obj W),
        (F.stageRestriction c k).map g ≫ (F.stageComparison c b).hom.app W =
          (F.stageComparison c a).hom.app V ≫ f) :
    IsColimit (F.stageRestrictionKanCocone c P L η) := by
  unfold stageRestrictionKanCocone
  exact TauCeti.isColimitStageRestrictionCocone (F.stageRestriction c)
    (fun {_ _} a ↦ F.stageTransition a)
    (fun {_ _} a ↦ F.stageComparison c a) P L η
    (F.stageIdentityIso (D := D)) (fun {_ _ _} a b ↦ F.stageCompositionIso a b)
    (F.stageComparison_id c) (fun {_ _ _} a b ↦ F.stageComparison_comp c a b) hObj hMor

section VaryingPresheaves

variable (Q : ∀ i, (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ A)
variable (p : ∀ ⦃i j : I⦄ (a : i ⟶ j), Q i ⟶ F.stageTransition a ⋙ Q j)
variable (M : I → (F.obj (.mk c.pt))ᵒᵖ ⥤ A)
variable (ε : ∀ i, Q i ⟶ F.stageRestriction c i ⋙ M i)
variable [∀ i, (M i).IsLeftKanExtension (ε i)]
variable
  (hpId : ∀ (i : I) (X : (F.obj (.mk (D.obj i)))ᵒᵖ),
    (p (𝟙 i)).app X ≫ (Q i).map ((F.stageIdentityIso (D := D) i).hom.app X) = 𝟙 _)
  (hpComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k) (X : (F.obj (.mk (D.obj i)))ᵒᵖ),
    (p (a ≫ b)).app X ≫ (Q k).map ((F.stageCompositionIso a b).hom.app X) =
      (p a).app X ≫ (p b).app ((F.stageTransition a).obj X))

/-- The left Kan extensions of a varying family of presheaves form a diagram
on the common target category. -/
def varyingStagePresheafKanDiagram : I ⥤ (F.obj (.mk c.pt))ᵒᵖ ⥤ A :=
  TauCeti.varyingStageKanDiagram (F.stageRestriction c) (fun {_ _} a ↦ F.stageTransition a)
    (fun {_ _} a ↦ F.stageComparison c a) Q (fun {_ _} a ↦ p a)
    (F.stageIdentityIso (D := D)) (fun {_ _ _} a b ↦ F.stageCompositionIso a b)
    (F.stageComparison_id c) (fun {_ _ _} a b ↦ F.stageComparison_comp c a b)
    hpId (fun {_ _ _} a b ↦ hpComp a b) M ε

local notation "Mdiagram" => F.varyingStagePresheafKanDiagram c Q
  (fun {_ _} f ↦ p f) M ε hpId (fun {_ _ _} f g ↦ hpComp f g)

/-- The stage object of the varying diagram is the supplied Kan extension. -/
@[simp]
theorem varyingStagePresheafKanDiagram_obj (i : I) : (Mdiagram).obj i = M i := by
  unfold varyingStagePresheafKanDiagram
  apply TauCeti.varyingStageKanDiagram_obj

/-- The map in the diagram of stage Kan extensions is determined on the
generators by the original presheaf transition and the cone comparison. -/
@[reassoc]
theorem varyingStagePresheafKanDiagram_unit_map_app {i j : I} (a : i ⟶ j)
    (V : (F.obj (.mk (D.obj i)))ᵒᵖ) :
    (ε i).app V ≫ eqToHom (congrArg (fun G ↦ G.obj ((F.stageRestriction c i).obj V))
        (F.varyingStagePresheafKanDiagram_obj c Q (fun {_ _} f ↦ p f) M ε hpId
          (fun {_ _ _} f g ↦ hpComp f g) i).symm) ≫
      ((Mdiagram).map a).app ((F.stageRestriction c i).obj V) ≫
      eqToHom (congrArg (fun G ↦ G.obj ((F.stageRestriction c i).obj V))
        (F.varyingStagePresheafKanDiagram_obj c Q (fun {_ _} f ↦ p f) M ε hpId
          (fun {_ _ _} f g ↦ hpComp f g) j)) =
      (p a).app V ≫ (ε j).app ((F.stageTransition a).obj V) ≫
        (M j).map ((F.stageComparison c a).hom.app V) := by
  unfold varyingStagePresheafKanDiagram
  exact TauCeti.varyingStageKanDiagram_unit_map_app (F.stageRestriction c)
    (fun {_ _} f ↦ F.stageTransition f) (fun {_ _} f ↦ F.stageComparison c f)
    Q (fun {_ _} f ↦ p f) (F.stageIdentityIso (D := D))
    (fun {_ _ _} f g ↦ F.stageCompositionIso f g) (F.stageComparison_id c)
    (fun {_ _ _} f g ↦ F.stageComparison_comp c f g) hpId
    (fun {_ _ _} f g ↦ hpComp f g) M ε a V

end VaryingPresheaves

end CategoryTheory.Pseudofunctor
