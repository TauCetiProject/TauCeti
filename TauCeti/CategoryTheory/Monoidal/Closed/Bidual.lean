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
import TauCeti.CategoryTheory.Monoidal.Braided.Basic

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

variable [BraidedCategory C] [Closed D] [Closed (A ⟶[C] D)] [Closed (A ⟶[C] 𝟙_ C)]
/-- Closedness of the tensor in the dual-tensor comparison. -/
local instance closedDualTensorObj : Closed ((tensorLeft (A ⟶[C] 𝟙_ C)).obj D) :=
  tensorClosed ‹_› ‹_›
/-- The braiding uses tensor notation, while the comparison uses the object of tensorLeft.
Both presentations use the same closed structure. -/
local instance closedDualTensor : Closed ((A ⟶[C] 𝟙_ C) ⊗ D) := tensorClosed ‹_› ‹_›

/-- Closedness of the tensor after braiding. -/
local instance closedTensorDual : Closed (D ⊗ (A ⟶[C] 𝟙_ C)) :=
  tensorClosed ‹_› ‹_›

/-- The internal identity is invertible by full faithfulness of tensoring with D. -/
local instance isIsoInternalIdentity : IsIso (MonoidalClosed.id D) := by
  rw [MonoidalClosed.id_eq, curry_eq]
  infer_instance

/-- For an invertible object `D`, the canonical isomorphism between the bidual `[[A, D], D]`
of `A` with respect to `D` and its bidual `[[A, 𝟙_ C], 𝟙_ C]` with respect to the unit.
It identifies the biduality maps by `doubleDualMapTo_comp_bidualIsoOfInvertible_hom`. -/
noncomputable def bidualIsoOfInvertible :
    ((A ⟶[C] D) ⟶[C] D) ≅ ((A ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) := by
  exact (asIso ((dualTensorIhom A).app D)).symm.ihomCongrLeft.app D ≪≫
    (β_ D (A ⟶[C] 𝟙_ C)).symm.ihomCongrLeft.app D ≪≫
    ihomCurryIso D (A ⟶[C] 𝟙_ C) D ≪≫
    (ihom (A ⟶[C] 𝟙_ C)).mapIso (asIso (MonoidalClosed.id D)).symm

/-- The comparison is precomposition followed by currying and cancellation. -/
theorem bidualIsoOfInvertible_hom :
    (bidualIsoOfInvertible A D).hom =
      (pre ((dualTensorIhom A).app D)).app D ≫
      (pre (β_ D (A ⟶[C] 𝟙_ C)).hom).app D ≫
      (ihomCurryIso D (A ⟶[C] 𝟙_ C) D).hom ≫
      (ihom (A ⟶[C] 𝟙_ C)).map (inv (MonoidalClosed.id D)) := by
  simp only [bidualIsoOfInvertible, Iso.trans_hom, Iso.app_hom, Iso.ihomCongrLeft_hom,
    Iso.symm_inv, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, asIso_inv]

/-- The inverse inserts the internal identity and undoes currying and restriction. -/
theorem bidualIsoOfInvertible_inv :
    (bidualIsoOfInvertible A D).inv =
      (ihom (A ⟶[C] 𝟙_ C)).map (MonoidalClosed.id D) ≫
      (ihomCurryIso D (A ⟶[C] 𝟙_ C) D).inv ≫
      (pre (β_ D (A ⟶[C] 𝟙_ C)).inv).app D ≫
      (pre (inv ((dualTensorIhom A).app D))).app D := by
  simp only [bidualIsoOfInvertible, Iso.trans_inv, Iso.app_inv, Iso.ihomCongrLeft_inv,
    Iso.symm_hom, Functor.mapIso_inv, Iso.symm_inv, asIso_hom, asIso_inv, Category.assoc]

/-- The comparison of biduals carries the biduality map for `D` to the usual one. -/
@[reassoc (attr := simp)]
theorem doubleDualMapTo_comp_bidualIsoOfInvertible_hom :
    doubleDualMapTo A D ≫ (bidualIsoOfInvertible A D).hom = doubleDualMap A := by
  let B := A ⟶[C] 𝟙_ C
  have hex : (α_ D B A).inv ≫ (β_ D B).hom ▷ A ≫ (β_ ((tensorLeft B).obj D) A).hom ≫
      (α_ A B D).inv =
      D ◁ (β_ B A).hom ≫ (β_ D (A ⊗ B)).hom := by
    rw [← cancel_epi (D ◁ (β_ B A).inv),
      whiskerLeft_braiding_inv_comp_braiding_whiskerRight_assoc]
    simp
  let e := asIso (MonoidalClosed.id D)
  rw [bidualIsoOfInvertible_hom, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  apply ((ihom B).mapIso e).comp_inv_eq.mpr
  dsimp only [e, Functor.mapIso_hom, asIso_hom]
  rw [MonoidalClosed.id_eq]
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
