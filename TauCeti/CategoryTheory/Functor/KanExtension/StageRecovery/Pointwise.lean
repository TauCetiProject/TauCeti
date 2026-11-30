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
  (hpId : ∀ (i : I) (X : (F.obj (.mk (D.obj i)))ᵒᵖ),
    (p (𝟙 i)).app X ≫ (P i).map ((F.stageIdentityIso (D := D) i).hom.app X) = 𝟙 _)
  (hpComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k) (X : (F.obj (.mk (D.obj i)))ᵒᵖ),
    (p (a ≫ b)).app X ≫ (P k).map ((F.stageCompositionIso a b).hom.app X) =
      (p a).app X ≫ (p b).app ((F.stageTransition a).obj X))
variable [∀ i : I, (F.stageRestriction c i).HasPointwiseLeftKanExtension (P i)]

/-- The diagram of pointwise left Kan extensions of a coherent system of
presheaves. Its object type is definitionally the chosen extension at each stage, so the
chosen units can be used directly in the transition formula. -/
@[expose]
def varyingStagePointwiseKanDiagram : I ⥤ (F.obj (.mk c.pt))ᵒᵖ ⥤ A :=
  (F.varyingStagePresheafKanDiagram c P (fun {_ _} f ↦ p f)
    (fun i ↦ pointwiseLeftKanExtension (F.stageRestriction c i) (P i))
    (fun i ↦ pointwiseLeftKanExtensionUnit (F.stageRestriction c i) (P i)) hpId
    (fun {_ _ _} a b ↦ hpComp a b)).copyObj
      (fun i ↦ pointwiseLeftKanExtension (F.stageRestriction c i) (P i)) fun i ↦ eqToIso
        (F.varyingStagePresheafKanDiagram_obj c P (fun {_ _} f ↦ p f) _ _ hpId
          (fun {_ _ _} a b ↦ hpComp a b) i)

local notation "G" => F.varyingStagePointwiseKanDiagram c P (fun {_ _} f ↦ p f)
  hpId (fun {_ _ _} a b ↦ hpComp a b)
local notation "ε" => fun i ↦ pointwiseLeftKanExtensionUnit (F.stageRestriction c i) (P i)

/-- At a stage, the assembled diagram recovers the chosen pointwise left Kan extension. -/
@[simp]
theorem varyingStagePointwiseKanDiagram_obj (i : I) :
    (G).obj i = pointwiseLeftKanExtension (F.stageRestriction c i) (P i) := by
  rfl

/-- The transition in the chosen Kan diagram restricts along the unit to the
given presheaf transition followed by base change to the cone point. -/
@[reassoc]
theorem varyingStagePointwiseKanDiagram_unit_map_app {i j : I} (a : i ⟶ j)
    (X : (F.obj (.mk (D.obj i)))ᵒᵖ) :
    ((ε) i).app X ≫ ((G).map a).app ((F.stageRestriction c i).obj X) =
      (p a).app X ≫ ((ε) j).app ((F.stageTransition a).obj X) ≫
        ((G).obj j).map ((F.stageComparison c a).hom.app X) := by
  unfold varyingStagePointwiseKanDiagram
  simp only [Functor.copyObj, NatTrans.comp_app, eqToIso.inv, eqToIso.hom,
    eqToHom_app]
  exact F.varyingStagePresheafKanDiagram_unit_map_app c P (fun {_ _} f ↦ p f) _ (ε)
    hpId (fun {_ _ _} a b ↦ hpComp a b) a X

end CategoryTheory.Pseudofunctor
