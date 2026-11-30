/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import TauCeti.CategoryTheory.Functor.KanExtension.StageRecovery.Pseudofunctor

/-!
# The diagram of pointwise stage Kan extensions

A compatible family of stage presheaves has a canonical diagram of chosen
pointwise left Kan extensions to the common limit site.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.Bicategory
  Opposite

namespace CategoryTheory.Pseudofunctor

universe v u

variable {I C : Type*} [Category I] [Category C]
variable (F : LocallyDiscrete C ⥤ᵖ Cat.{v, u}) {D : I ⥤ C} (c : Cocone D)
variable {A : Type*} [Category* A]
variable (P : ∀ i, (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ A)
variable (p : ∀ ⦃i j : I⦄ (a : i ⟶ j), P i ⟶ F.stageTransition (D := D) a ⋙ P j)
variable
  (pId : ∀ i, p (𝟙 i) = whiskerRight (F.stageIdentityIso (D := D) i).inv (P i))
  (pComp : ∀ ⦃i j k : I⦄ (f : i ⟶ j) (g : j ⟶ k),
    p (f ≫ g) = (p f ≫ whiskerLeft (F.stageTransition (D := D) f) (p g)) ≫
      whiskerRight (F.stageCompositionIso (D := D) f g).inv (P k))
variable [hKan : ∀ i : I, (F.stageRestriction c i).HasPointwiseLeftKanExtension (P i)]

include pId in
private theorem stagePointwise_hId (i : I) (X : (F.obj (.mk (D.obj i)))ᵒᵖ) :
    (p (𝟙 i)).app X ≫ (P i).map ((F.stageIdentityIso (D := D) i).hom.app X) = 𝟙 _ := by
  have e : (p (𝟙 i)).app X = (P i).map ((F.stageIdentityIso (D := D) i).inv.app X) :=
    NatTrans.congr_app (pId i) X
  rw [e, ← Functor.map_comp, Iso.inv_hom_id_app, (P i).map_id]
  rfl

include pComp in
private theorem stagePointwise_hComp {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (X : (F.obj (.mk (D.obj i)))ᵒᵖ) :
    (p (a ≫ b)).app X ≫ (P k).map ((F.stageCompositionIso (D := D) a b).hom.app X) =
      (p a).app X ≫ (p b).app ((F.stageTransition a).obj X) := by
  have e := NatTrans.congr_app (pComp a b) X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at e
  have e' : (p (a ≫ b)).app X =
      ((p a).app X ≫ (p b).app ((F.stageTransition a).obj X)) ≫
        (P k).map ((F.stageCompositionIso (D := D) a b).inv.app X) := e
  rw [e', Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  exact congrArg (((p a).app X ≫ (p b).app ((F.stageTransition a).obj X)) ≫ ·)
    ((P k).map_id ((F.stageTransition a ⋙ F.stageTransition b).obj X)) |>.trans
      (Category.comp_id _)

/-- The diagram of pointwise left Kan extensions of a coherent system of
presheaves. Its object type is definitionally the chosen extension at each stage, so the
chosen units can be used directly in the transition formula. -/
@[expose]
def varyingStagePointwiseKanDiagram : I ⥤ (F.obj (.mk c.pt))ᵒᵖ ⥤ A := by
  let M (i : I) := pointwiseLeftKanExtension (F.stageRestriction c i) (P i)
  let ε (i : I) := pointwiseLeftKanExtensionUnit (F.stageRestriction c i) (P i)
  letI (i : I) : (M i).IsLeftKanExtension (ε i) :=
    (pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
      (F.stageRestriction c i) (P i)).isLeftKanExtension
  let hId : ∀ (i : I) (X : (F.obj (.mk (D.obj i)))ᵒᵖ),
      (p (𝟙 i)).app X ≫ (P i).map ((F.stageIdentityIso (D := D) i).hom.app X) = 𝟙 _ := by
    exact stagePointwise_hId F P (fun {_ _} f ↦ p f) pId
  let hComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k)
      (X : (F.obj (.mk (D.obj i)))ᵒᵖ),
      (p (a ≫ b)).app X ≫ (P k).map ((F.stageCompositionIso a b).hom.app X) =
        (p a).app X ≫ (p b).app ((F.stageTransition a).obj X) := by
    intro i j k a b
    exact stagePointwise_hComp F P (fun {_ _} f ↦ p f)
      (fun {_ _ _} f g ↦ pComp f g) a b
  exact (F.varyingStagePresheafKanDiagram c P (fun {_ _} f ↦ p f) M ε hId
    (fun {_ _ _} a b ↦ hComp a b)).copyObj M fun i ↦ eqToIso
      (F.varyingStagePresheafKanDiagram_obj c P (fun {_ _} f ↦ p f) M ε hId
        (fun {_ _ _} a b ↦ hComp a b) i)

local notation "G" => F.varyingStagePointwiseKanDiagram c P (fun {_ _} f ↦ p f)
  pId (fun {_ _ _} a b ↦ pComp a b)
local notation "ε" => fun i ↦ pointwiseLeftKanExtensionUnit (F.stageRestriction c i) (P i)

/-- At a stage, the assembled diagram recovers the chosen pointwise left Kan extension. -/
@[simp]
theorem varyingStagePointwiseKanDiagram_obj (i : I) :
    (G).obj i = pointwiseLeftKanExtension (F.stageRestriction c i) (P i) := by
  rfl

/-- The object at each stage is the chosen pointwise extension, with its usual unit. -/
def varyingStagePointwiseKanDiagramIsPointwise (i : I) :
    (LeftExtension.mk ((G).obj i) ((ε) i)).IsPointwiseLeftKanExtension :=
  pointwiseLeftKanExtensionIsPointwiseLeftKanExtension (F.stageRestriction c i) (P i)

/-- The transition in the chosen Kan diagram restricts along the unit to the
given presheaf transition followed by base change to the cone point. -/
@[reassoc]
theorem varyingStagePointwiseKanDiagram_unit_map_app {i j : I} (a : i ⟶ j)
    (X : (F.obj (.mk (D.obj i)))ᵒᵖ) :
    ((ε) i).app X ≫ ((G).map a).app ((F.stageRestriction c i).obj X) =
      (p a).app X ≫ ((ε) j).app ((F.stageTransition a).obj X) ≫
        ((G).obj j).map ((F.stageComparison c a).hom.app X) := by
  let M (i : I) := pointwiseLeftKanExtension (F.stageRestriction c i) (P i)
  let (i : I) : (M i).IsLeftKanExtension ((ε) i) :=
    (pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
      (F.stageRestriction c i) (P i)).isLeftKanExtension
  unfold varyingStagePointwiseKanDiagram
  simp only [Functor.copyObj, NatTrans.comp_app, eqToIso.inv, eqToIso.hom,
    eqToHom_app]
  exact F.varyingStagePresheafKanDiagram_unit_map_app c P (fun {_ _} f ↦ p f) M (ε)
    (stagePointwise_hId F P (fun {_ _} f ↦ p f) pId)
    (fun {_ _ _} a b ↦ stagePointwise_hComp F P (fun {_ _} f ↦ p f)
      (fun {_ _ _} f g ↦ pComp f g) a b) a X

end CategoryTheory.Pseudofunctor
