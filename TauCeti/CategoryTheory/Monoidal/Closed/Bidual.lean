/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import TauCeti.CategoryTheory.Monoidal.Closed.Dualizable
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# Biduality with an invertible target

For an invertible object `D`, `bidualIsoOfInvertible` identifies the bidual with
respect to `D` with the bidual with respect to the unit. This is the object comparison
between Verdier and naive biduality when the dualizing object is invertible.
The comparison carries evaluation into `D` to evaluation into the unit.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (A D : C) [Closed A] [IsInvertible D]

/-- For an invertible target the dual-tensor comparison is invertible without a chosen dual. -/
instance _root_.CategoryTheory.MonoidalClosed.isIso_dualTensorIhom_app_of_isInvertible :
    IsIso ((dualTensorIhom A).app D) := by
  let : HasLeftDual D := Classical.choice (IsInvertible.nonempty_hasLeftDual D)
  exact isIso_dualTensorIhom_app_of_hasLeftDual A D

variable [BraidedCategory C] [Closed D] [Closed (A ⟶[C] D)] [Closed (A ⟶[C] 𝟙_ C)]
  [Closed ((A ⟶[C] 𝟙_ C) ⊗ D)] [Closed (D ⊗ (A ⟶[C] 𝟙_ C))]

/-- For an invertible object `D`, the canonical isomorphism between the bidual `[[A, D], D]`
of `A` with respect to `D` and its bidual `[[A, 𝟙_ C], 𝟙_ C]` with respect to the unit.
It identifies the biduality maps by `doubleDualMapTo_comp_bidualIsoOfInvertible_hom`. -/
noncomputable def bidualIsoOfInvertible :
    ((A ⟶[C] D) ⟶[C] D) ≅ ((A ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) := by
  exact (asIso (pre (B := (A ⟶[C] 𝟙_ C) ⊗ D) ((dualTensorIhom A).app D))).app D ≪≫
    (asIso (pre (β_ D (A ⟶[C] 𝟙_ C)).hom)).app D ≪≫
    ihomCurryIso D (A ⟶[C] 𝟙_ C) D ≪≫
    (ihom (A ⟶[C] 𝟙_ C)).mapIso
      (asIso ((ihom.coev D).app (𝟙_ C)) ≪≫ (ihom D).mapIso (ρ_ D)).symm

/-- The comparison is precomposition followed by currying and cancellation. -/
theorem bidualIsoOfInvertible_hom :
    (bidualIsoOfInvertible A D).hom =
      (pre (B := (A ⟶[C] 𝟙_ C) ⊗ D) ((dualTensorIhom A).app D)).app D ≫
      (pre (β_ D (A ⟶[C] 𝟙_ C)).hom).app D ≫
      (ihomCurryIso D (A ⟶[C] 𝟙_ C) D).hom ≫
      (ihom (A ⟶[C] 𝟙_ C)).map
        ((ihom D).map (ρ_ D).inv ≫ inv ((ihom.coev D).app (𝟙_ C))) := (rfl)

/-- The inverse inserts the tensor adjunction unit and undoes currying and restriction. -/
theorem bidualIsoOfInvertible_inv :
    (bidualIsoOfInvertible A D).inv =
      (ihom (A ⟶[C] 𝟙_ C)).map ((ihom.coev D).app (𝟙_ C) ≫ (ihom D).map (ρ_ D).hom) ≫
      (ihomCurryIso D (A ⟶[C] 𝟙_ C) D).inv ≫
      ((asIso (pre (β_ D (A ⟶[C] 𝟙_ C)).hom)).app D).inv ≫
      ((asIso (pre (B := (A ⟶[C] 𝟙_ C) ⊗ D) ((dualTensorIhom A).app D))).app D).inv := by
  simp only [bidualIsoOfInvertible, Iso.trans_inv, Category.assoc, Functor.mapIso_inv,
    Iso.symm_inv, Iso.trans_hom, Functor.mapIso_hom]
  exact (rfl)

/-- The comparison of biduals carries the biduality map for `D` to the usual one. -/
@[reassoc (attr := simp)]
theorem doubleDualMapTo_comp_bidualIsoOfInvertible_hom :
    doubleDualMapTo A D ≫ (bidualIsoOfInvertible A D).hom = doubleDualMap A := by
  let B := A ⟶[C] 𝟙_ C
  have hex : (α_ D B A).inv ≫ (β_ D B).hom ▷ A ≫ (β_ (B ⊗ D) A).hom ≫ (α_ A B D).inv =
      D ◁ (β_ B A).hom ≫ (β_ D (A ⊗ B)).hom := by
    rw [braiding_naturality_left_assoc, braiding_tensor_left_hom, braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  let e := asIso ((ihom.coev D).app (𝟙_ C)) ≪≫ (ihom D).mapIso (ρ_ D)
  rw [bidualIsoOfInvertible_hom, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  apply ((ihom B).mapIso e).comp_inv_eq.mpr
  dsimp only [e, Functor.mapIso_hom, Iso.trans_hom, asIso_hom]
  rw [← curry_eq]
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre_app, uncurry_pre_app,
    uncurry_doubleDualMapTo, braiding_naturality_left_assoc, ← uncurry_eq,
    dualTensorIhom_app, uncurry_curry, uncurry_natural_right, uncurry_doubleDualMap,
    uncurry_natural_left, uncurry_curry, whiskerLeft_comp, Category.assoc]
  have h := congrArg (fun f => f ≫ (ihom.ev A).app (𝟙_ C) ▷ D ≫ (λ_ D).hom) hex
  simp only [Category.assoc] at h
  rw [h, ← braiding_naturality_right_assoc]
  dsimp only [Functor.id_obj, B]
  rw [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end TauCeti
