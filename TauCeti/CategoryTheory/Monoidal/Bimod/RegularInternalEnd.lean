/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
public import TauCeti.CategoryTheory.Monoidal.Rigid.PairMonoid
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# The internal end of the regular right module

The pairing is oriented with evaluation from A tensor L to the tensor unit.
The left action on L transposes right multiplication on A.

References: EGNO, Tensor Categories, Example 7.12.8 and (7.34), printed p. 156;
the authors' corrections of 2026-12-17, p. 7.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj
open MonoidalOpposite

namespace Bimod.RegularInternalEnd

variable {C : Type*} [Category* C] [MonoidalCategory C]
  (A : Mon C) (L : C) [P : ExactPairing L A.X]

/-- The left action on L is the transpose of right multiplication on A. -/
@[expose] def dualLeftAction : A.X ⊗ L ⟶ L :=
  tensorLeftHomEquiv (A.X ⊗ L) L A.X (𝟙_ C)
    ((α_ A.X A.X L).inv ≫ (μ : A.X ⊗ A.X ⟶ A.X) ▷ L ≫ ε_ L A.X) ≫
      (ρ_ L).hom

/-- Evaluation of the transposed action is evaluation after right multiplication. -/
@[reassoc] theorem dualLeftAction_evaluation :
    A.X ◁ dualLeftAction A L ≫ ε_ L A.X =
      (α_ A.X A.X L).inv ≫ (μ : A.X ⊗ A.X ⟶ A.X) ▷ L ≫ ε_ L A.X := by
  let f := (α_ A.X A.X L).inv ≫ (μ : A.X ⊗ A.X ⟶ A.X) ▷ L ≫ ε_ L A.X
  calc
    _ = (tensorLeftHomEquiv (A.X ⊗ L) L A.X (𝟙_ C)).symm
        ((tensorLeftHomEquiv (A.X ⊗ L) L A.X (𝟙_ C)) f) := by
      dsimp [dualLeftAction, tensorLeftHomEquiv, f]
      monoidal
    _ = f := (tensorLeftHomEquiv (A.X ⊗ L) L A.X (𝟙_ C)).symm_apply_apply f

/-- The transposed left action is unital. -/
theorem dualLeftAction_one :
    (η : 𝟙_ C ⟶ A.X) ▷ L ≫ dualLeftAction A L = (λ_ L).hom := by
  apply (cancel_mono (ρ_ L).inv).1
  apply (tensorLeftHomEquiv (𝟙_ C ⊗ L) L A.X (𝟙_ C)).symm.injective
  calc
    _ = A.X ◁ ((η : 𝟙_ C ⟶ A.X) ▷ L) ≫ A.X ◁ dualLeftAction A L ≫
        ε_ L A.X := by
      dsimp [tensorLeftHomEquiv]
      monoidal
    _ = A.X ◁ ((η : 𝟙_ C ⟶ A.X) ▷ L) ≫ (α_ A.X A.X L).inv ≫
        (μ : A.X ⊗ A.X ⟶ A.X) ▷ L ≫ ε_ L A.X := by
      rw [dualLeftAction_evaluation]
    _ = (α_ A.X (𝟙_ C) L).inv ≫
        (A.X ◁ (η : 𝟙_ C ⟶ A.X) ≫ μ) ▷ L ≫ ε_ L A.X := by monoidal
    _ = _ := by
      rw [MonObj.mul_one]
      dsimp [tensorLeftHomEquiv]
      monoidal

/-- The transposed action respects multiplication on A. -/
theorem dualLeftAction_assoc :
    (μ : A.X ⊗ A.X ⟶ A.X) ▷ L ≫ dualLeftAction A L =
      (α_ A.X A.X L).hom ≫ A.X ◁ dualLeftAction A L ≫ dualLeftAction A L := by
  apply (cancel_mono (ρ_ L).inv).1
  apply (tensorLeftHomEquiv ((A.X ⊗ A.X) ⊗ L) L A.X (𝟙_ C)).symm.injective
  have hr : A.X ◁ (α_ A.X A.X L).hom ≫ A.X ◁ A.X ◁ dualLeftAction A L ≫
      A.X ◁ dualLeftAction A L ≫ ε_ L A.X =
      𝟙 _ ⊗≫ ((μ : A.X ⊗ A.X ⟶ A.X) ▷ A.X ≫ μ) ▷ L ⊗≫ ε_ L A.X := by
    rw [dualLeftAction_evaluation]
    calc
      _ = (𝟙 _ ⊗≫ ((A.X ⊗ A.X) ◁ dualLeftAction A L ≫
          (μ : A.X ⊗ A.X ⟶ A.X) ▷ L)) ≫ ε_ L A.X := by monoidal
      _ = (𝟙 _ ⊗≫ (μ : A.X ⊗ A.X ⟶ A.X) ▷ (A.X ⊗ L)) ≫
          A.X ◁ dualLeftAction A L ≫ ε_ L A.X := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by rw [dualLeftAction_evaluation]; monoidal
  calc
    _ = A.X ◁ ((μ : A.X ⊗ A.X ⟶ A.X) ▷ L) ≫
        A.X ◁ dualLeftAction A L ≫ ε_ L A.X := by
      dsimp [tensorLeftHomEquiv]
      monoidal
    _ = A.X ◁ ((μ : A.X ⊗ A.X ⟶ A.X) ▷ L) ≫ (α_ A.X A.X L).inv ≫
        (μ : A.X ⊗ A.X ⟶ A.X) ▷ L ≫ ε_ L A.X := by
      rw [dualLeftAction_evaluation]
    _ = 𝟙 _ ⊗≫ (A.X ◁ (μ : A.X ⊗ A.X ⟶ A.X) ≫ μ) ▷ L ⊗≫ ε_ L A.X := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((μ : A.X ⊗ A.X ⟶ A.X) ▷ A.X ≫ μ) ▷ L ⊗≫ ε_ L A.X := by
      rw [MonObj.mul_assoc]
      monoidal
    _ = _ := by
      rw [← hr]
      dsimp [tensorLeftHomEquiv]
      monoidal

/-- The representing A–A-bimodule, with transposed left action and regular right action. -/
@[expose] def bimodule : Bimod A A where
  X := L ⊗ A.X
  actLeft := (α_ A.X L A.X).inv ≫ dualLeftAction A L ▷ A.X
  one_actLeft := by
    calc
      _ = 𝟙 _ ⊗≫ ((η : 𝟙_ C ⟶ A.X) ▷ L ≫ dualLeftAction A L) ▷ A.X := by monoidal
      _ = _ := by rw [dualLeftAction_one]; monoidal
  left_assoc := by
    calc
      _ = 𝟙 _ ⊗≫ ((μ : A.X ⊗ A.X ⟶ A.X) ▷ L ≫ dualLeftAction A L) ▷ A.X := by
        monoidal
      _ = _ := by rw [dualLeftAction_assoc]; monoidal
  actRight := (α_ L A.X A.X).hom ≫ L ◁ (μ : A.X ⊗ A.X ⟶ A.X)
  actRight_one := by
    calc
      _ = 𝟙 _ ⊗≫ L ◁ (A.X ◁ (η : 𝟙_ C ⟶ A.X) ≫ μ) := by monoidal
      _ = _ := by rw [MonObj.mul_one]; monoidal
  right_assoc := by
    calc
      _ = 𝟙 _ ⊗≫ L ◁ (A.X ◁ (μ : A.X ⊗ A.X ⟶ A.X) ≫ μ) := by monoidal
      _ = 𝟙 _ ⊗≫ L ◁ ((μ : A.X ⊗ A.X ⟶ A.X) ▷ A.X ≫ μ) := by
        rw [MonObj.mul_assoc]
        monoidal
      _ = _ := by monoidal
  middle_assoc := by
    calc
      _ = 𝟙 _ ⊗≫ (dualLeftAction A L ▷ (A.X ⊗ A.X) ≫
          L ◁ (μ : A.X ⊗ A.X ⟶ A.X)) := by monoidal
      _ = 𝟙 _ ⊗≫ ((A.X ⊗ L) ◁ (μ : A.X ⊗ A.X ⟶ A.X) ≫
          dualLeftAction A L ▷ A.X) := by rw [← whisker_exchange]
      _ = _ := by monoidal

/-- Uncurrying the transposed left action produces the balance relation on A. -/
theorem uncurry_leftAction (X : C) (g : X ⟶ L ⊗ A.X) :
    (tensorLeftHomEquiv (A.X ⊗ X) L A.X A.X).symm
      (A.X ◁ g ≫ (α_ A.X L A.X).inv ≫ dualLeftAction A L ▷ A.X) =
    (α_ A.X A.X X).inv ≫ (μ : A.X ⊗ A.X ⟶ A.X) ▷ X ≫
      (tensorLeftHomEquiv X L A.X A.X).symm g := by
  let g' : X ⟶ L ⊗ A.X := g
  change (tensorLeftHomEquiv (A.X ⊗ X) L A.X A.X).symm
    (A.X ◁ g' ≫ (α_ A.X L A.X).inv ≫ dualLeftAction A L ▷ A.X) =
      (α_ A.X A.X X).inv ≫ (μ : A.X ⊗ A.X ⟶ A.X) ▷ X ≫
        (tensorLeftHomEquiv X L A.X A.X).symm g'
  calc
    _ = A.X ◁ A.X ◁ g' ≫ (𝟙 _ ⊗≫
        (A.X ◁ dualLeftAction A L ≫ ε_ L A.X) ▷ A.X ⊗≫ 𝟙 _) := by
      dsimp [tensorLeftHomEquiv]
      monoidal
    _ = A.X ◁ A.X ◁ g' ≫ (𝟙 _ ⊗≫
        ((α_ A.X A.X L).inv ≫ (μ : A.X ⊗ A.X ⟶ A.X) ▷ L ≫ ε_ L A.X) ▷
          A.X ⊗≫ 𝟙 _) := by rw [dualLeftAction_evaluation]
    _ = 𝟙 _ ⊗≫ ((A.X ⊗ A.X) ◁ g' ≫
        (μ : A.X ⊗ A.X ⟶ A.X) ▷ (L ⊗ A.X)) ⊗≫ ε_ L A.X ▷ A.X ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((μ : A.X ⊗ A.X ⟶ A.X) ▷ X ≫ A.X ◁ g') ⊗≫
        ε_ L A.X ▷ A.X ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by dsimp [tensorLeftHomEquiv]; monoidal

/-- Uncurrying the right action produces right A-linearity of the evaluation. -/
theorem uncurry_rightAction (X : C) (g : X ⟶ L ⊗ A.X) :
    (tensorLeftHomEquiv (X ⊗ A.X) L A.X A.X).symm
      (g ▷ A.X ≫ (α_ L A.X A.X).hom ≫ L ◁ (μ : A.X ⊗ A.X ⟶ A.X)) =
    (α_ A.X X A.X).inv ≫ (tensorLeftHomEquiv X L A.X A.X).symm g ▷ A.X ≫
      (μ : A.X ⊗ A.X ⟶ A.X) := by
  let g' : X ⟶ L ⊗ A.X := g
  change (tensorLeftHomEquiv (X ⊗ A.X) L A.X A.X).symm
    (g' ▷ A.X ≫ (α_ L A.X A.X).hom ≫ L ◁ (μ : A.X ⊗ A.X ⟶ A.X)) =
      (α_ A.X X A.X).inv ≫ (tensorLeftHomEquiv X L A.X A.X).symm g' ▷ A.X ≫
        (μ : A.X ⊗ A.X ⟶ A.X)
  calc
    _ = 𝟙 _ ⊗≫ (A.X ◁ g') ▷ A.X ⊗≫
        ((A.X ⊗ L) ◁ (μ : A.X ⊗ A.X ⟶ A.X) ≫ ε_ L A.X ▷ A.X) ⊗≫ 𝟙 _ := by
      dsimp [tensorLeftHomEquiv]
      monoidal
    _ = 𝟙 _ ⊗≫ (A.X ◁ g') ▷ A.X ⊗≫
        (ε_ L A.X ▷ (A.X ⊗ A.X) ≫ (𝟙_ C) ◁ (μ : A.X ⊗ A.X ⟶ A.X)) ⊗≫
          𝟙 _ := by rw [whisker_exchange]
    _ = _ := by dsimp [tensorLeftHomEquiv]; monoidal

/-- Left A-linearity of the transpose is equivalent to balance of its evaluation. -/
theorem leftAction_iff_balanced (V : Bimod A A) (g : V.X ⟶ (bimodule A L).X) :
    V.actLeft ≫ g = A.X ◁ g ≫ (bimodule A L).actLeft ↔
      (μ : A.X ⊗ A.X ⟶ A.X) ▷ V.X ≫ (tensorLeftHomEquiv V.X L A.X A.X).symm g =
        (α_ A.X A.X V.X).hom ≫ A.X ◁ V.actLeft ≫
          (tensorLeftHomEquiv V.X L A.X A.X).symm g := by
  let g' : V.X ⟶ L ⊗ A.X := g
  change (V.actLeft ≫ g' = A.X ◁ g' ≫ (α_ A.X L A.X).inv ≫
    dualLeftAction A L ▷ A.X) ↔
      (μ : A.X ⊗ A.X ⟶ A.X) ▷ V.X ≫ (tensorLeftHomEquiv V.X L A.X A.X).symm g' =
        (α_ A.X A.X V.X).hom ≫ A.X ◁ V.actLeft ≫
          (tensorLeftHomEquiv V.X L A.X A.X).symm g'
  constructor
  · intro h
    have h' := congrArg (tensorLeftHomEquiv (A.X ⊗ V.X) L A.X A.X).symm h
    rw [tensorLeftHomEquiv_symm_naturality, uncurry_leftAction] at h'
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      (congrArg (fun f ↦ (α_ A.X A.X V.X).hom ≫ f) h').symm
  · intro h
    apply (tensorLeftHomEquiv (A.X ⊗ V.X) L A.X A.X).symm.injective
    rw [tensorLeftHomEquiv_symm_naturality, uncurry_leftAction]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      (congrArg (fun f ↦ (α_ A.X A.X V.X).inv ≫ f) h).symm

/-- Right A-linearity of the transpose is equivalent to right A-linearity of evaluation. -/
theorem rightAction_iff_linear (V : Bimod A A) (g : V.X ⟶ (bimodule A L).X) :
    V.actRight ≫ g = g ▷ A.X ≫ (bimodule A L).actRight ↔
      (α_ A.X V.X A.X).hom ≫ A.X ◁ V.actRight ≫
          (tensorLeftHomEquiv V.X L A.X A.X).symm g =
        (tensorLeftHomEquiv V.X L A.X A.X).symm g ▷ A.X ≫
          (μ : A.X ⊗ A.X ⟶ A.X) := by
  let g' : V.X ⟶ L ⊗ A.X := g
  change (V.actRight ≫ g' = g' ▷ A.X ≫ (α_ L A.X A.X).hom ≫
    L ◁ (μ : A.X ⊗ A.X ⟶ A.X)) ↔
      (α_ A.X V.X A.X).hom ≫ A.X ◁ V.actRight ≫
          (tensorLeftHomEquiv V.X L A.X A.X).symm g' =
        (tensorLeftHomEquiv V.X L A.X A.X).symm g' ▷ A.X ≫
          (μ : A.X ⊗ A.X ⟶ A.X)
  constructor
  · intro h
    have h' := congrArg (tensorLeftHomEquiv (V.X ⊗ A.X) L A.X A.X).symm h
    rw [tensorLeftHomEquiv_symm_naturality, uncurry_rightAction] at h'
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      congrArg (fun f ↦ (α_ A.X V.X A.X).hom ≫ f) h'
  · intro h
    apply (tensorLeftHomEquiv (V.X ⊗ A.X) L A.X A.X).symm.injective
    rw [tensorLeftHomEquiv_symm_naturality, uncurry_rightAction]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (fun f ↦ (α_ A.X V.X A.X).inv ≫ f) h

/-- Maps into the regular internal end represent balanced right-linear evaluations. -/
@[expose] def balancedRepresentingEquiv (V : Bimod A A) :
    (V ⟶ bimodule A L) ≃ BalancedHom
      ((ofRightMod A).obj (Mod.regular (mop A.X))) V
      ((ofRightMod A).obj (Mod.regular (mop A.X))) where
  toFun g := by
    let h : A.X ⊗ V.X ⟶ A.X := (tensorLeftHomEquiv V.X L A.X A.X).symm g.hom
    refine { hom := h, balanced := ?_, left_act_hom := ?_, right_act_hom := ?_ }
    · exact (leftAction_iff_balanced A L V g.hom).mp g.left_act_hom
    · change (α_ (𝟙_ C) A.X V.X).inv ≫ (λ_ A.X).hom ▷ V.X ≫ h =
        (𝟙_ C) ◁ h ≫ (λ_ A.X).hom
      monoidal
    · exact (rightAction_iff_linear A L V g.hom).mp g.right_act_hom
  invFun f := by
    let h : A.X ⊗ V.X ⟶ A.X := f.hom
    let g : V.X ⟶ L ⊗ A.X := tensorLeftHomEquiv V.X L A.X A.X h
    refine { hom := g, left_act_hom := ?_, right_act_hom := ?_ }
    · apply (leftAction_iff_balanced A L V g).mpr
      change (μ : A.X ⊗ A.X ⟶ A.X) ▷ V.X ≫
        (tensorLeftHomEquiv V.X L A.X A.X).symm
          (tensorLeftHomEquiv V.X L A.X A.X h) = _
      simp only [g, Equiv.symm_apply_apply]
      exact f.balanced
    · apply (rightAction_iff_linear A L V g).mpr
      change (α_ A.X V.X A.X).hom ≫ A.X ◁ V.actRight ≫
        (tensorLeftHomEquiv V.X L A.X A.X).symm
          (tensorLeftHomEquiv V.X L A.X A.X h) = _
      simp only [g, Equiv.symm_apply_apply]
      exact f.right_act_hom
  left_inv g := by
    apply Bimod.hom_ext
    exact (tensorLeftHomEquiv V.X L A.X A.X).apply_symm_apply g.hom
  right_inv f := by
    apply BalancedHom.ext
    exact (tensorLeftHomEquiv V.X L A.X A.X).symm_apply_apply f.hom

/-- The internal unit is the transpose of regular multiplication, equation (7.34). -/
@[expose] def unit : regular A ⟶ bimodule A L := by
  let g : A.X ⟶ L ⊗ A.X := tensorLeftHomEquiv A.X L A.X A.X (μ : A.X ⊗ A.X ⟶ A.X)
  refine { hom := g, left_act_hom := ?_, right_act_hom := ?_ }
  · apply (leftAction_iff_balanced A L (regular A) g).mpr
    change (μ : A.X ⊗ A.X ⟶ A.X) ▷ A.X ≫
      (tensorLeftHomEquiv A.X L A.X A.X).symm g =
      (α_ A.X A.X A.X).hom ≫ A.X ◁ (μ : A.X ⊗ A.X ⟶ A.X) ≫
        (tensorLeftHomEquiv A.X L A.X A.X).symm g
    simp only [g, Equiv.symm_apply_apply]
    exact MonObj.mul_assoc A.X
  · apply (rightAction_iff_linear A L (regular A) g).mpr
    change (α_ A.X A.X A.X).hom ≫ A.X ◁ (μ : A.X ⊗ A.X ⟶ A.X) ≫
      (tensorLeftHomEquiv A.X L A.X A.X).symm g =
      (tensorLeftHomEquiv A.X L A.X A.X).symm g ▷ A.X ≫
        (μ : A.X ⊗ A.X ⟶ A.X)
    simp only [g, Equiv.symm_apply_apply]
    exact (MonObj.mul_assoc A.X).symm

/-- The carrier of the internal unit has the explicit EGNO formula. -/
theorem unit_hom : (unit A L).hom =
    (λ_ A.X).inv ≫ (η_ L A.X) ▷ A.X ≫ (α_ L A.X A.X).hom ≫
      L ◁ (μ : A.X ⊗ A.X ⟶ A.X) := rfl

/-- The pairing multiplication composes evaluations in the right-module order. -/
theorem uncurry_pairing_mul :
    (tensorLeftHomEquiv ((L ⊗ A.X) ⊗ (L ⊗ A.X)) L A.X A.X).symm P.monObj.mul =
      (α_ A.X (L ⊗ A.X) (L ⊗ A.X)).inv ≫
        ((tensorLeftHomEquiv (L ⊗ A.X) L A.X A.X).symm (𝟙 _)) ▷ (L ⊗ A.X) ≫
        (tensorLeftHomEquiv (L ⊗ A.X) L A.X A.X).symm (𝟙 _) := by
  rw [ExactPairing.monObj_mul]
  dsimp [tensorLeftHomEquiv]
  simp only [whiskerLeft_id, Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ ((A.X ⊗ L) ◁ ε_ L A.X ≫
        ε_ L A.X ▷ (𝟙_ C)) ▷ A.X ⊗≫ (λ_ A.X).hom := by monoidal
    _ = 𝟙 _ ⊗≫ (ε_ L A.X ▷ (A.X ⊗ L) ≫
        (𝟙_ C) ◁ ε_ L A.X) ▷ A.X ⊗≫ (λ_ A.X).hom := by
      rw [whisker_exchange]
    _ = _ := by monoidal

/-- Multiplication of arbitrary represented maps evaluates the first and then the second map. -/
theorem uncurry_pairing_mul_comp {X Y : C} (f : X ⟶ L ⊗ A.X) (g : Y ⟶ L ⊗ A.X) :
    (tensorLeftHomEquiv (X ⊗ Y) L A.X A.X).symm ((f ⊗ₘ g) ≫ P.monObj.mul) =
      (α_ A.X X Y).inv ≫ (tensorLeftHomEquiv X L A.X A.X).symm f ▷ Y ≫
        (tensorLeftHomEquiv Y L A.X A.X).symm g := by
  let e : A.X ⊗ (L ⊗ A.X) ⟶ A.X :=
    (α_ A.X L A.X).inv ≫ ε_ L A.X ▷ A.X ≫ (λ_ A.X).hom
  have h : (tensorLeftHomEquiv (X ⊗ Y) L A.X A.X).symm
      (((f ⊗ₘ g) ≫ (α_ L A.X (L ⊗ A.X)).hom) ≫ L ◁ e) =
      (tensorLeftHomEquiv (X ⊗ Y) L A.X (A.X ⊗ (L ⊗ A.X))).symm
        ((f ⊗ₘ g) ≫ (α_ L A.X (L ⊗ A.X)).hom) ≫ e := by
    apply (tensorLeftHomEquiv (X ⊗ Y) L A.X A.X).injective
    rw [Equiv.apply_symm_apply, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply]
  rw [ExactPairing.monObj_mul, ← Category.assoc]
  change (tensorLeftHomEquiv (X ⊗ Y) L A.X A.X).symm
    (((f ⊗ₘ g) ≫ (α_ L A.X (L ⊗ A.X)).hom) ≫ L ◁ e) = _
  rw [h, tensorLeftHomEquiv_tensor, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rfl

/-- Evaluating the internal unit is regular multiplication. -/
@[simp] theorem uncurry_unit :
    (tensorLeftHomEquiv A.X L A.X A.X).symm (unit A L).hom =
      (μ : A.X ⊗ A.X ⟶ A.X) :=
  (tensorLeftHomEquiv A.X L A.X A.X).symm_apply_apply _

/-- Evaluation at the unit of A retracts the carrier map of the internal unit. -/
@[expose] def unitRetraction : L ⊗ A.X ⟶ A.X :=
    (λ_ (L ⊗ A.X)).inv ≫ (η : 𝟙_ C ⟶ A.X) ▷ (L ⊗ A.X) ≫
      (tensorLeftHomEquiv (L ⊗ A.X) L A.X A.X).symm (𝟙 _)

/-- Equation (7.34) is a split monomorphism on carriers. -/
@[simp] theorem unit_retraction :
    (unit A L).hom ≫ unitRetraction A L = 𝟙 A.X := by
  let u : A.X ⟶ L ⊗ A.X := (unit A L).hom
  let e : A.X ⊗ (L ⊗ A.X) ⟶ A.X :=
    (tensorLeftHomEquiv (L ⊗ A.X) L A.X A.X).symm (𝟙 _)
  have h : A.X ◁ u ≫ e = (μ : A.X ⊗ A.X ⟶ A.X) := by
    have hu := uncurry_unit A L
    change A.X ◁ u ≫ (α_ A.X L A.X).inv ≫ ε_ L A.X ▷ A.X ≫ (λ_ A.X).hom = _ at hu
    dsimp [e, tensorLeftHomEquiv]
    simp only [whiskerLeft_id, Category.id_comp]
    exact hu
  change u ≫ (λ_ (L ⊗ A.X)).inv ≫ (η : 𝟙_ C ⟶ A.X) ▷ (L ⊗ A.X) ≫ e = 𝟙 A.X
  calc
    _ = (λ_ A.X).inv ≫ (𝟙_ C) ◁ u ≫
        (η : 𝟙_ C ⟶ A.X) ▷ (L ⊗ A.X) ≫ e := by
      rw [leftUnitor_inv_naturality_assoc]
    _ = (λ_ A.X).inv ≫ (η : 𝟙_ C ⟶ A.X) ▷ A.X ≫ A.X ◁ u ≫ e := by
      rw [whisker_exchange_assoc]
    _ = (λ_ A.X).inv ≫ (η : 𝟙_ C ⟶ A.X) ▷ A.X ≫ (μ : A.X ⊗ A.X ⟶ A.X) := by rw [h]
    _ = _ := by rw [MonObj.one_mul, Iso.inv_hom_id]

/-- Equation (7.34) preserves the ambient unit of the pairing monoid. -/
theorem unit_one : (η : 𝟙_ C ⟶ A.X) ≫ (unit A L).hom = P.monObj.one := by
  let u : A.X ⟶ L ⊗ A.X := (unit A L).hom
  have hu : (tensorLeftHomEquiv A.X L A.X A.X).symm u = (μ : A.X ⊗ A.X ⟶ A.X) := uncurry_unit A L
  change (η : 𝟙_ C ⟶ A.X) ≫ u = P.monObj.one
  rw [ExactPairing.monObj_one]
  apply (tensorLeftHomEquiv (𝟙_ C) L A.X A.X).symm.injective
  rw [tensorLeftHomEquiv_symm_naturality, hu, MonObj.mul_one]
  have h := tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft (Y := L) (Y' := A.X) (𝟙 A.X)
  simpa only [whiskerLeft_id, Category.comp_id] using h.symm

/-- Equation (7.34) preserves the ambient multiplication in the right-module order. -/
theorem unit_mul : (μ : A.X ⊗ A.X ⟶ A.X) ≫ (unit A L).hom =
    ((unit A L).hom ⊗ₘ (unit A L).hom) ≫ P.monObj.mul := by
  let u : A.X ⟶ L ⊗ A.X := (unit A L).hom
  have hu : (tensorLeftHomEquiv A.X L A.X A.X).symm u = (μ : A.X ⊗ A.X ⟶ A.X) := uncurry_unit A L
  change (μ : A.X ⊗ A.X ⟶ A.X) ≫ u = (u ⊗ₘ u) ≫ P.monObj.mul
  apply (tensorLeftHomEquiv (A.X ⊗ A.X) L A.X A.X).symm.injective
  rw [tensorLeftHomEquiv_symm_naturality, hu, uncurry_pairing_mul_comp, hu]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    (congrArg (fun f ↦ (α_ A.X A.X A.X).inv ≫ f) (MonObj.mul_assoc A.X)).symm

/-- Equation (7.34) as an ambient morphism of monoid objects. -/
@[expose] noncomputable def unitMonHom : A ⟶ @Mon.mk C _ _ (L ⊗ A.X) P.monObj :=
  Mon.Hom.mk' (unit A L).hom (unit_one A L) (unit_mul A L)

/-- The pairing multiplication is balanced over the regular algebra. -/
theorem pairing_mul_balanced :
    (bimodule A L).actRight ▷ (bimodule A L).X ≫ P.monObj.mul =
      (α_ (bimodule A L).X A.X (bimodule A L).X).hom ≫
        (bimodule A L).X ◁ (bimodule A L).actLeft ≫ P.monObj.mul := by
  change ((α_ L A.X A.X).hom ≫ L ◁ (μ : A.X ⊗ A.X ⟶ A.X)) ▷ (L ⊗ A.X) ≫ P.monObj.mul =
    (α_ (L ⊗ A.X) A.X (L ⊗ A.X)).hom ≫
      (L ⊗ A.X) ◁ ((α_ A.X L A.X).inv ≫ dualLeftAction A L ▷ A.X) ≫ P.monObj.mul
  rw [ExactPairing.monObj_mul]
  calc
    _ = 𝟙 _ ⊗≫ L ◁ ((μ : A.X ⊗ A.X ⟶ A.X) ▷ L ≫ ε_ L A.X) ▷ A.X ⊗≫
        (ρ_ L).hom ▷ A.X := by monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((α_ A.X A.X L).hom ≫ A.X ◁ dualLeftAction A L ≫ ε_ L A.X) ▷ A.X ⊗≫
        (ρ_ L).hom ▷ A.X := by
      have h := dualLeftAction_evaluation A L
      have h' := congrArg (fun f ↦ (α_ A.X A.X L).hom ≫ f) h
      simp only [Iso.hom_inv_id_assoc] at h'
      rw [h']
    _ = _ := by monoidal

/-- Pairing multiplication is compatible with the left action on its first factor. -/
theorem pairing_mul_left_linear :
    (α_ A.X (bimodule A L).X (bimodule A L).X).inv ≫
      (bimodule A L).actLeft ▷ (bimodule A L).X ≫ P.monObj.mul =
        A.X ◁ P.monObj.mul ≫ (bimodule A L).actLeft := by
  change (α_ A.X (L ⊗ A.X) (L ⊗ A.X)).inv ≫
    ((α_ A.X L A.X).inv ≫ dualLeftAction A L ▷ A.X) ▷ (L ⊗ A.X) ≫ P.monObj.mul =
      A.X ◁ P.monObj.mul ≫ (α_ A.X L A.X).inv ≫ dualLeftAction A L ▷ A.X
  rw [ExactPairing.monObj_mul]
  calc
    _ = 𝟙 _ ⊗≫ (dualLeftAction A L ▷ (A.X ⊗ L) ≫ L ◁ ε_ L A.X) ▷ A.X ⊗≫
      (ρ_ L).hom ▷ A.X := by monoidal
    _ = 𝟙 _ ⊗≫ ((A.X ⊗ L) ◁ ε_ L A.X ≫ dualLeftAction A L ▷ (𝟙_ C)) ▷ A.X ⊗≫
      (ρ_ L).hom ▷ A.X := by rw [← whisker_exchange]
    _ = _ := by monoidal

/-- Pairing multiplication is compatible with the right action on its second factor. -/
theorem pairing_mul_right_linear :
    (α_ (bimodule A L).X (bimodule A L).X A.X).hom ≫
      (bimodule A L).X ◁ (bimodule A L).actRight ≫ P.monObj.mul =
        P.monObj.mul ▷ A.X ≫ (bimodule A L).actRight := by
  change (α_ (L ⊗ A.X) (L ⊗ A.X) A.X).hom ≫
    (L ⊗ A.X) ◁ ((α_ L A.X A.X).hom ≫ L ◁ (μ : A.X ⊗ A.X ⟶ A.X)) ≫ P.monObj.mul =
      P.monObj.mul ▷ A.X ≫ (α_ L A.X A.X).hom ≫ L ◁ (μ : A.X ⊗ A.X ⟶ A.X)
  rw [ExactPairing.monObj_mul]
  calc
    _ = 𝟙 _ ⊗≫ L ◁ ((A.X ⊗ L) ◁ (μ : A.X ⊗ A.X ⟶ A.X) ≫ ε_ L A.X ▷ A.X) ⊗≫
      (ρ_ L).hom ▷ A.X := by monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (ε_ L A.X ▷ (A.X ⊗ A.X) ≫ (𝟙_ C) ◁ (μ : A.X ⊗ A.X ⟶ A.X)) ⊗≫
      (ρ_ L).hom ▷ A.X := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- The middle-evaluation multiplication, bundled with all three balanced-map laws. -/
@[expose] noncomputable def balancedMul :
    BalancedHom (bimodule A L) (bimodule A L) (bimodule A L) where
  hom := P.monObj.mul
  balanced := pairing_mul_balanced A L
  left_act_hom := pairing_mul_left_linear A L
  right_act_hom := pairing_mul_right_linear A L

/-- Multiplication by (7.34) on the left is the transposed left action. -/
theorem unit_pairing_mul : (unit A L).hom ▷ (bimodule A L).X ≫ P.monObj.mul =
    (bimodule A L).actLeft := by
  let u : A.X ⟶ L ⊗ A.X := (unit A L).hom
  change u ▷ (L ⊗ A.X) ≫ P.monObj.mul = (α_ A.X L A.X).inv ≫ dualLeftAction A L ▷ A.X
  apply (tensorLeftHomEquiv (A.X ⊗ (L ⊗ A.X)) L A.X A.X).symm.injective
  have h := uncurry_pairing_mul_comp A L u (𝟙 (L ⊗ A.X))
  simp only [MonoidalCategory.tensorHom_def, whiskerLeft_id, Category.comp_id] at h
  have hu : (tensorLeftHomEquiv A.X L A.X A.X).symm u = (μ : A.X ⊗ A.X ⟶ A.X) := uncurry_unit A L
  rw [hu] at h
  have ha := uncurry_leftAction A L (L ⊗ A.X) (𝟙 (L ⊗ A.X))
  simp only [whiskerLeft_id, Category.id_comp] at ha
  exact h.trans ha.symm

/-- Multiplication by (7.34) on the right is regular right multiplication. -/
theorem pairing_mul_unit : (bimodule A L).X ◁ (unit A L).hom ≫ P.monObj.mul =
    (bimodule A L).actRight := by
  let u : A.X ⟶ L ⊗ A.X := (unit A L).hom
  change (L ⊗ A.X) ◁ u ≫ P.monObj.mul = (α_ L A.X A.X).hom ≫ L ◁ (μ : A.X ⊗ A.X ⟶ A.X)
  apply (tensorLeftHomEquiv ((L ⊗ A.X) ⊗ A.X) L A.X A.X).symm.injective
  have h := uncurry_pairing_mul_comp A L (𝟙 (L ⊗ A.X)) u
  simp only [MonoidalCategory.tensorHom_def, id_whiskerRight, Category.id_comp] at h
  have hu : (tensorLeftHomEquiv A.X L A.X A.X).symm u = (μ : A.X ⊗ A.X ⟶ A.X) := uncurry_unit A L
  rw [hu] at h
  have ha := uncurry_rightAction A L (L ⊗ A.X) (𝟙 (L ⊗ A.X))
  simp only [id_whiskerRight, Category.id_comp] at ha
  exact h.trans ha.symm

section RelativeTensor
variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Descend a balanced right-linear evaluation through the native relative tensor quotient. -/
@[expose] noncomputable def balancedDesc (V : Bimod A A)
    (f : BalancedHom ((ofRightMod A).obj (Mod.regular (mop A.X))) V
      ((ofRightMod A).obj (Mod.regular (mop A.X)))) :
    (rightModTensor V).obj (Mod.regular (mop A.X)) ⟶ Mod.regular (mop A.X) := by
  let M := Mod.regular (mop A.X)
  let T := unmop ((rightModTensor V).obj M).X
  let d : T ⟶ A.X := rightModTensorDesc V (M := M) f.hom f.balanced
  let π : A.X ⊗ V.X ⟶ T := rightModTensorπ V M
  have hπ : π ≫ d = f.hom := rightModTensorπ_rightModTensorDesc V f.hom f.balanced
  have hact := rightModTensorπ_whiskerRight_smul V M
  change π ▷ A.X ≫ γ[mop A.X, ((rightModTensor V).obj M).X].unmop =
    (α_ A.X V.X A.X).hom ≫ A.X ◁ V.actRight ≫ π at hact
  have : Epi (π ▷ A.X) := by
    change Epi (rightModTensorπ V M ▷ A.X)
    infer_instance
  refine Mod.Hom.mk' d.mop ?_
  apply Quiver.Hom.unmop_inj
  change γ[mop A.X, ((rightModTensor V).obj M).X].unmop ≫ d =
    d ▷ A.X ≫ (μ : A.X ⊗ A.X ⟶ A.X)
  apply (cancel_epi (π ▷ A.X)).1
  rw [← Category.assoc, hact]
  simp only [Category.assoc]
  rw [hπ, ← comp_whiskerRight_assoc, hπ]
  exact f.right_act_hom

/-- A right-module map gives a balanced evaluation on the relative tensor generators. -/
@[expose] noncomputable def balancedEvaluation (V : Bimod A A)
    (f : (rightModTensor V).obj (Mod.regular (mop A.X)) ⟶ Mod.regular (mop A.X)) :
    BalancedHom ((ofRightMod A).obj (Mod.regular (mop A.X))) V
      ((ofRightMod A).obj (Mod.regular (mop A.X))) := by
  let M := Mod.regular (mop A.X)
  let T := unmop ((rightModTensor V).obj M).X
  let π : A.X ⊗ V.X ⟶ T := rightModTensorπ V M
  let φ : T ⟶ A.X := f.hom.unmop
  refine { hom := π ≫ φ, balanced := ?_, left_act_hom := ?_, right_act_hom := ?_ }
  · have h := rightModTensorπ_condition V M
    change (μ : A.X ⊗ A.X ⟶ A.X) ▷ V.X ≫ π =
      (α_ A.X A.X V.X).hom ≫ A.X ◁ V.actLeft ≫ π at h
    change (μ : A.X ⊗ A.X ⟶ A.X) ▷ V.X ≫ (π ≫ φ) =
      (α_ A.X A.X V.X).hom ≫ A.X ◁ V.actLeft ≫ (π ≫ φ)
    simpa only [Category.assoc] using congrArg (fun h ↦ h ≫ φ) h
  · change (α_ (𝟙_ C) A.X V.X).inv ≫ (λ_ A.X).hom ▷ V.X ≫ (π ≫ φ) =
      (𝟙_ C) ◁ (π ≫ φ) ≫ (λ_ A.X).hom
    monoidal
  · have hf := Quiver.Hom.mop_inj (IsModHom.smul_hom (A := mop A.X) (f := f.hom))
    change γ[mop A.X, ((rightModTensor V).obj M).X].unmop ≫ φ =
      φ ▷ A.X ≫ (μ : A.X ⊗ A.X ⟶ A.X) at hf
    have h := rightModTensorπ_whiskerRight_smul V M
    change π ▷ A.X ≫ γ[mop A.X, ((rightModTensor V).obj M).X].unmop =
      (α_ A.X V.X A.X).hom ≫ A.X ◁ V.actRight ≫ π at h
    change (α_ A.X V.X A.X).hom ≫ A.X ◁ V.actRight ≫ (π ≫ φ) =
      (π ≫ φ) ▷ A.X ≫ (μ : A.X ⊗ A.X ⟶ A.X)
    calc
      _ = π ▷ A.X ≫ γ[mop A.X, ((rightModTensor V).obj M).X].unmop ≫ φ := by
        simpa only [Category.assoc] using (congrArg (fun h ↦ h ≫ φ) h).symm
      _ = π ▷ A.X ≫ φ ▷ A.X ≫ (μ : A.X ⊗ A.X ⟶ A.X) := by rw [hf]
      _ = _ := by rw [comp_whiskerRight_assoc]

/-- The descended map restricts to the original balanced map. -/
@[reassoc (attr := simp)] theorem quotient_balancedDesc (V : Bimod A A)
    (f : BalancedHom ((ofRightMod A).obj (Mod.regular (mop A.X))) V
      ((ofRightMod A).obj (Mod.regular (mop A.X)))) :
    rightModTensorπ V (Mod.regular (mop A.X)) ≫ (balancedDesc A V f).hom.unmop = f.hom :=
  rightModTensorπ_rightModTensorDesc V f.hom f.balanced

/-- The native relative tensor represents balanced right-linear evaluations. -/
@[expose] noncomputable def balancedQuotientHomEquiv (V : Bimod A A) :
    ((rightModTensor V).obj (Mod.regular (mop A.X)) ⟶ Mod.regular (mop A.X)) ≃
      BalancedHom ((ofRightMod A).obj (Mod.regular (mop A.X))) V
        ((ofRightMod A).obj (Mod.regular (mop A.X))) where
  toFun := balancedEvaluation A V
  invFun := balancedDesc A V
  left_inv f := by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_hom_ext V
    rw [quotient_balancedDesc]
    rfl
  right_inv f := by
    apply BalancedHom.ext
    exact quotient_balancedDesc A V f

/-- The regular internal end represents maps out of the regular relative tensor. -/
@[expose] noncomputable def representingEquiv (V : Bimod A A) :
    (V ⟶ bimodule A L) ≃
      ((rightModTensor V).obj (Mod.regular (mop A.X)) ⟶ Mod.regular (mop A.X)) :=
  (balancedRepresentingEquiv A L V).trans (balancedQuotientHomEquiv A V).symm

/-- The representing map evaluates on the native relative tensor generators. -/
@[reassoc (attr := simp)] theorem quotient_representingEquiv (V : Bimod A A)
    (g : V ⟶ bimodule A L) :
    rightModTensorπ V (Mod.regular (mop A.X)) ≫
        ((representingEquiv A L V) g).hom.unmop =
      (tensorLeftHomEquiv V.X L A.X A.X).symm g.hom :=
  quotient_balancedDesc A V ((balancedRepresentingEquiv A L V) g)

/-- The representing equivalence is contravariantly natural in the bimodule. -/
theorem representingEquiv_naturality {V V' : Bimod A A}
    (f : V' ⟶ V) (g : V ⟶ bimodule A L) :
    representingEquiv A L V' (f ≫ g) =
      (rightModTensorMap f).app (Mod.regular (mop A.X)) ≫ representingEquiv A L V g := by
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  let M := Mod.regular (mop A.X)
  let T := unmop ((rightModTensor V).obj M).X
  let T' := unmop ((rightModTensor V').obj M).X
  let π : A.X ⊗ V.X ⟶ T := rightModTensorπ V M
  let π' : A.X ⊗ V'.X ⟶ T' := rightModTensorπ V' M
  let φ : T ⟶ A.X := ((representingEquiv A L V) g).hom.unmop
  let φ' : T' ⟶ A.X := ((representingEquiv A L V') (f ≫ g)).hom.unmop
  let F : T' ⟶ T := ((rightModTensorMap f).app M).hom.unmop
  let g' : V.X ⟶ L ⊗ A.X := g.hom
  have h : π ≫ φ = (tensorLeftHomEquiv V.X L A.X A.X).symm g' :=
    quotient_representingEquiv A L V g
  have h' : π' ≫ φ' = (tensorLeftHomEquiv V'.X L A.X A.X).symm (f.hom ≫ g') :=
    quotient_representingEquiv A L V' (f ≫ g)
  have hF := rightModTensorπ_rightModTensorMap_app_hom f M
  change π' ≫ F = A.X ◁ f.hom ≫ π at hF
  have : Epi π' := by change Epi (rightModTensorπ V' M); infer_instance
  change φ' = F ≫ φ
  apply (cancel_epi π').1
  rw [h', ← Category.assoc, hF, Category.assoc, h,
    tensorLeftHomEquiv_symm_naturality]

/-- Evaluation of the regular internal end on the regular right module. -/
@[expose] noncomputable def evaluation :
    (rightModTensor (bimodule A L)).obj (Mod.regular (mop A.X)) ⟶
      Mod.regular (mop A.X) := representingEquiv A L (bimodule A L) (𝟙 _)

/-- Evaluation on a quotient generator uses the chosen exact pairing. -/
@[reassoc (attr := simp)] theorem quotient_evaluation :
    rightModTensorπ (bimodule A L) (Mod.regular (mop A.X)) ≫
        (evaluation A L).hom.unmop =
      (α_ A.X L A.X).inv ≫ (ε_ L A.X) ▷ A.X ≫ (λ_ A.X).hom := by
  rw [evaluation, quotient_representingEquiv]
  change A.X ◁ 𝟙 (L ⊗ A.X) ≫ _ = _
  simp only [whiskerLeft_id, Category.id_comp]

/-- The representing equivalence sends the internal unit to the native tensor unit comparison. -/
theorem representingEquiv_unit : representingEquiv A L (regular A) (unit A L) =
    (rightModTensorRegularIso A).hom.app (Mod.regular (mop A.X)) := by
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext (regular A)
  rw [quotient_representingEquiv, rightModTensorπ_rightModTensorRegularIso_hom_app_hom]
  change (tensorLeftHomEquiv A.X L A.X A.X).symm
    (tensorLeftHomEquiv A.X L A.X A.X (μ : A.X ⊗ A.X ⟶ A.X)) = _
  exact (tensorLeftHomEquiv A.X L A.X A.X).symm_apply_apply _

/-- Internal multiplication descends the existing pairing multiplication. -/
@[expose] noncomputable def mul :
    (bimodule A L).tensorBimod (bimodule A L) ⟶ bimodule A L :=
  tensorBimodDesc (balancedMul A L)

/-- The internal multiplication has the middle-evaluation formula on quotient generators. -/
@[reassoc (attr := simp)] theorem quotient_mul :
    tensorπ (bimodule A L) (bimodule A L) ≫ (mul A L).hom = P.monObj.mul :=
  tensorπ_tensorBimodDesc_hom (balancedMul A L)

/-- The internal unit acts as the native left unitor. -/
theorem unit_mul_internal : (unit A L) ▷ (bimodule A L) ≫ mul A L = (λ_ (bimodule A L)).hom := by
  apply tensorBimod_hom_ext
  rw [whiskerRight_def]
  simp only [comp_hom', tensorπ_whiskerRight_hom_assoc, quotient_mul, tensorπ_leftUnitor_hom_hom]
  exact unit_pairing_mul A L

/-- The internal unit acts as the native right unitor. -/
theorem mul_unit_internal : (bimodule A L) ◁ (unit A L) ≫ mul A L = (ρ_ (bimodule A L)).hom := by
  apply tensorBimod_hom_ext
  rw [whiskerLeft_def]
  simp only [comp_hom', tensorπ_whiskerLeft_hom_assoc, quotient_mul, tensorπ_rightUnitor_hom_hom]
  exact pairing_mul_unit A L

/-- The descended multiplication is associative in the native monoidal category of bimodules. -/
theorem mul_assoc_internal : (mul A L) ▷ (bimodule A L) ≫ mul A L =
    (α_ (bimodule A L) (bimodule A L) (bimodule A L)).hom ≫
      (bimodule A L) ◁ (mul A L) ≫ mul A L := by
  apply tensorBimod_hom_ext
  rw [whiskerRight_def, whiskerLeft_def]
  simp only [comp_hom']
  apply (cancel_epi (tensorπ (bimodule A L) (bimodule A L) ▷ (bimodule A L).X)).1
  let B := bimodule A L
  let m : B.X ⊗ B.X ⟶ B.X := P.monObj.mul
  have hq : tensorπ B B ≫ (mul A L).hom = m := quotient_mul A L
  have hα := tensorπ_associator_hom_hom B B B
  change tensorπ B B ▷ B.X ≫ tensorπ (B.tensorBimod B) B ≫ (α_ B B B).hom.hom =
    (α_ B.X B.X B.X).hom ≫ B.X ◁ tensorπ B B ≫ tensorπ B (B.tensorBimod B) at hα
  change tensorπ B B ▷ B.X ≫ (tensorπ (B.tensorBimod B) B ≫
    (whiskerRight (mul A L) B).hom ≫ (mul A L).hom) =
    tensorπ B B ▷ B.X ≫ (tensorπ (B.tensorBimod B) B ≫
      (α_ B B B).hom.hom ≫ (whiskerLeft B (mul A L)).hom ≫ (mul A L).hom)
  rw [tensorπ_whiskerRight_hom_assoc, hq, ← comp_whiskerRight_assoc, hq]
  have hα' := congrArg (fun f ↦ f ≫ (whiskerLeft B (mul A L)).hom ≫ (mul A L).hom) hα
  simp only [Category.assoc] at hα'
  rw [hα']
  rw [tensorπ_whiskerLeft_hom_assoc, hq, ← whiskerLeft_comp_assoc, hq]
  let _ : MonObj B.X := P.monObj
  exact MonObj.mul_assoc B.X

/-- The regular right module's internal endomorphism algebra in A–A-bimodules. -/
@[expose, instance_reducible] noncomputable def monObj : MonObj (bimodule A L) where
  one := unit A L
  mul := mul A L
  one_mul := unit_mul_internal A L
  mul_one := mul_unit_internal A L
  mul_assoc := mul_assoc_internal A L

/-- Sequential evaluation transported through the native relative tensor composition comparison. -/
@[expose] noncomputable def sequentialEvaluation :
    (rightModTensor ((bimodule A L).tensorBimod (bimodule A L))).obj
      (Mod.regular (mop A.X)) ⟶ Mod.regular (mop A.X) :=
  (rightModTensorCompIso (bimodule A L) (bimodule A L)).inv.app (Mod.regular (mop A.X)) ≫
    (rightModTensor (bimodule A L)).map (evaluation A L) ≫ evaluation A L

/-- Both native quotient generators identify sequential evaluation with pairing multiplication. -/
@[reassoc] theorem quotient_sequentialEvaluation :
    A.X ◁ tensorπ (bimodule A L) (bimodule A L) ≫
      rightModTensorπ ((bimodule A L).tensorBimod (bimodule A L)) (Mod.regular (mop A.X)) ≫
        (sequentialEvaluation A L).hom.unmop =
      (tensorLeftHomEquiv ((L ⊗ A.X) ⊗ (L ⊗ A.X)) L A.X A.X).symm P.monObj.mul := by
  let B := bimodule A L
  let M := Mod.regular (mop A.X)
  let T := unmop ((rightModTensor B).obj M).X
  let S := unmop ((rightModTensor B).obj ((rightModTensor B).obj M)).X
  let U := unmop ((rightModTensor (B.tensorBimod B)).obj M).X
  let q : (L ⊗ A.X) ⊗ (L ⊗ A.X) ⟶ (B.tensorBimod B).X := tensorπ B B
  let π : A.X ⊗ (L ⊗ A.X) ⟶ T := rightModTensorπ B M
  let π' : T ⊗ (L ⊗ A.X) ⟶ S := rightModTensorπ B ((rightModTensor B).obj M)
  let π'' : A.X ⊗ (B.tensorBimod B).X ⟶ U := rightModTensorπ (B.tensorBimod B) M
  let c : U ⟶ S := ((rightModTensorCompIso B B).inv.app M).hom.unmop
  let F : S ⟶ T := ((rightModTensor B).map (evaluation A L)).hom.unmop
  let e : T ⟶ A.X := (evaluation A L).hom.unmop
  let e' : A.X ⊗ (L ⊗ A.X) ⟶ A.X := (tensorLeftHomEquiv (L ⊗ A.X) L A.X A.X).symm (𝟙 (L ⊗ A.X))
  have hc := whiskerLeft_tensorπ_rightModTensorπ_rightModTensorCompIso_inv_app_hom B B M
  change A.X ◁ q ≫ π'' ≫ c = (α_ A.X (L ⊗ A.X) (L ⊗ A.X)).inv ≫ π ▷ (L ⊗ A.X) ≫ π' at hc
  have hF := rightModTensorπ_map_hom B (evaluation A L)
  change π' ≫ F = e ▷ (L ⊗ A.X) ≫ π at hF
  have hF' : π' ≫ F ≫ e = e ▷ (L ⊗ A.X) ≫ π ≫ e := by
    simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ e) hF
  have he : π ≫ e = e' := quotient_representingEquiv A L B (𝟙 B)
  change A.X ◁ q ≫ π'' ≫ c ≫ F ≫ e = _
  calc
    _ = (α_ A.X (L ⊗ A.X) (L ⊗ A.X)).inv ≫ π ▷ (L ⊗ A.X) ≫ π' ≫ F ≫ e := by
      simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ F ≫ e) hc
    _ = (α_ A.X (L ⊗ A.X) (L ⊗ A.X)).inv ≫ π ▷ (L ⊗ A.X) ≫ e ▷ (L ⊗ A.X) ≫ π ≫ e := by rw [hF']
    _ = (α_ A.X (L ⊗ A.X) (L ⊗ A.X)).inv ≫ (π ≫ e) ▷ (L ⊗ A.X) ≫ π ≫ e := by
      rw [comp_whiskerRight_assoc]
    _ = (α_ A.X (L ⊗ A.X) (L ⊗ A.X)).inv ≫ e' ▷ (L ⊗ A.X) ≫ e' := by rw [he]
    _ = (tensorLeftHomEquiv ((L ⊗ A.X) ⊗ (L ⊗ A.X)) L A.X A.X).symm P.monObj.mul := by
      exact (uncurry_pairing_mul A L).symm

/-- Internal multiplication represents sequential evaluation in the native right-module action. -/
theorem representingEquiv_mul :
    representingEquiv A L ((bimodule A L).tensorBimod (bimodule A L)) (mul A L) =
      sequentialEvaluation A L := by
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext ((bimodule A L).tensorBimod (bimodule A L))
  apply (cancel_epi (A.X ◁ tensorπ (bimodule A L) (bimodule A L))).1
  rw [quotient_representingEquiv]
  let m : ((bimodule A L).tensorBimod (bimodule A L)).X ⟶ L ⊗ A.X := (mul A L).hom
  let q : (L ⊗ A.X) ⊗ (L ⊗ A.X) ⟶ ((bimodule A L).tensorBimod (bimodule A L)).X :=
    tensorπ (bimodule A L) (bimodule A L)
  change A.X ◁ q ≫ (tensorLeftHomEquiv _ L A.X A.X).symm m = _
  rw [← tensorLeftHomEquiv_symm_naturality]
  have hq : q ≫ m = P.monObj.mul := quotient_mul A L
  rw [hq]
  exact (quotient_sequentialEvaluation A L).symm

end RelativeTensor
end Bimod.RegularInternalEnd
