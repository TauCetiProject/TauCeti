/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Functor.KanExtension.Stage.Recovery.Diagram
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Stage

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
  (F.stageLimitFunctor c i).op

/-- The presheaf-domain functor along a stage arrow. -/
abbrev stageTransition {i j : I} (a : i ⟶ j) :
    (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ (F.obj (.mk (D.obj j)))ᵒᵖ :=
  (F.stageFunctor D a).op

/-- The comparison of a stage transition followed by a cone leg with the direct cone leg. -/
abbrev stageComparison {i j : I} (a : i ⟶ j) :
    F.stageTransition (D := D) a ⋙ F.stageRestriction c j ≅ F.stageRestriction c i :=
  NatIso.op (F.stageLimitFunctorIso c a).symm

/-- The identity comparison for the presheaf-domain transition. -/
abbrev stageIdentityIso (i : I) :
    F.stageTransition (D := D) (𝟙 i) ≅ 𝟭 (F.obj (.mk (D.obj i)))ᵒᵖ :=
  (NatIso.op (F.stageFunctorId D i)).symm

/-- The composition comparison for presheaf-domain transitions. -/
abbrev stageCompositionIso {i j k : I} (a : i ⟶ j) (b : j ⟶ k) :
    F.stageTransition (D := D) (a ≫ b) ≅ F.stageTransition a ⋙ F.stageTransition b :=
  (NatIso.op (F.stageFunctorComp D a b)).symm

/-- The cone comparison on opposite objects is the inverse of the base-change comparison. -/
theorem stageComparison_hom_app_unop {i j : I} (a : i ⟶ j)
    (V : (F.obj (.mk (D.obj i)))ᵒᵖ) :
    ((F.stageComparison c a).hom.app V).unop = (F.stageLimitFunctorIso c a).inv.app V.unop :=
  rfl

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
    leftUnitor_hom_app, unop_comp, stageComparison_hom_app_unop]
  have h := (Iso.inv_eq_inv ((F.stageLimitFunctorIso c (𝟙 i)).app X.unop)
    ((F.stageLimitFunctor c i).mapIso ((F.stageFunctorId D i).app X.unop))).mpr
    (F.stageLimitFunctorIso_id_hom_app c i X.unop)
  -- The unop of the whiskered unit comparison is definitionally this base-changed inverse.
  exact h.trans (Category.id_comp _).symm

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
    Category.id_comp, Category.assoc, stageComparison_hom_app_unop]
  have h := (Iso.inv_eq_inv ((F.stageLimitFunctorIso c (a ≫ b)).app X.unop)
    ((F.stageLimitFunctor c k).mapIso ((F.stageFunctorComp D a b).app X.unop) ≪≫
      (F.stageLimitFunctorIso c b).app ((F.stageFunctor D a).obj X.unop) ≪≫
        (F.stageLimitFunctorIso c a).app X.unop)).mpr
    (F.stageLimitFunctorIso_comp_hom_app c a b X.unop).symm
  simp only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, Category.assoc] at h
  -- The unop of the whiskered composition comparison is definitionally this base-changed inverse.
  exact h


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
        (F.stageComparison c a).hom.app V ≫ f :=
  TauCeti.exists_mixedStageHom_of_sameStageHom (F.stageRestriction c)
    (fun {_ _} a ↦ F.stageTransition a) (fun {_ _} a ↦ F.stageComparison c a)
    (fun {_ _ _} a b ↦ F.stageCompositionIso a b)
    (fun {_ _ _} a b ↦ F.stageComparison_comp c a b) same V W f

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
on the common target category. Its object at each stage is definitionally the supplied
extension. -/
@[expose]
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
    (ε i).app V ≫ ((Mdiagram).map a).app ((F.stageRestriction c i).obj V) =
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
