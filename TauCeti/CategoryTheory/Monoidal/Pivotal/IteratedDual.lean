/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.IteratedDual
public import TauCeti.Data.ZMod.Two

/-!
# Parity of iterated duals in a pivotal category

The chosen pivotal isomorphism identifies each signed iterated dual with the one two levels
higher. Composing these comparisons or their inverses gives an isomorphism from each level
to its representative at level zero or one. The construction uses `pivotalIsoApp` and
`iteratedDualRightDualIso` for each forward step and `Int.inductionOn'` to transport in
both directions.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategory C]

/-- A positive full turn is the pivotal map followed by two changes of winding level
using the chosen right duals. -/
noncomputable def iteratedDualPivotalIso (n : ℤ) (X : C) :
    iteratedDual n X ≅ iteratedDual (n + 1 + 1) X :=
  pivotalIsoApp (iteratedDual n X) ≪≫
    (iteratedDualRightDualIso n X).symm.rightAdjointMate ≪≫
    iteratedDualRightDualIso (n + 1) X

/-- The full-turn comparison uses the pivotal map and the two chosen right-dual comparisons. -/
theorem iteratedDualPivotalIso_def (n : ℤ) (X : C) :
    iteratedDualPivotalIso n X =
      pivotalIsoApp (iteratedDual n X) ≪≫
        (iteratedDualRightDualIso n X).symm.rightAdjointMate ≪≫
        iteratedDualRightDualIso (n + 1) X :=
  (rfl)

@[simp]
theorem iteratedDualPivotalIso_zero (X : C) :
    iteratedDualPivotalIso 0 X = pivotalIsoApp X := by
  have h₀ : iteratedDualRightDualIso 0 X = Iso.refl _ :=
    iteratedDualRightDualIso_natCast 0 X
  have h₁ : iteratedDualRightDualIso (0 + 1) X = Iso.refl _ :=
    iteratedDualRightDualIso_natCast 1 X
  unfold iteratedDualPivotalIso
  erw [h₀, h₁]
  -- The first two successor levels agree with the chosen right duals by computation.
  change pivotalIsoApp X ≪≫ (Iso.refl (Xᘁ : C)).symm.rightAdjointMate ≪≫ Iso.refl _ = _
  ext
  simp

/-- The full-turn map commutes with isomorphisms of the generating object. -/
@[reassoc]
theorem iteratedDualPivotalIso_hom_naturality (n : ℤ) {X Y : C} (e : X ≅ Y) :
    (iteratedDualPivotalIso n X).hom ≫ (iteratedDualMapIso (n + 1 + 1) e).hom =
      (iteratedDualMapIso n e).hom ≫ (iteratedDualPivotalIso n Y).hom := by
  have naturality := iteratedDualRightDualIso_hom_naturality n e.symm
  simp only [iteratedDualMapIso_symm, Iso.symm_hom, Iso.symm_inv] at naturality
  have h : (iteratedDualMapIso (n + 1) e).inv ≫ (iteratedDualRightDualIso n X).inv =
      (iteratedDualRightDualIso n Y).inv ≫ (iteratedDualMapIso n e).homᘁ := by
    rwa [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simp only [iteratedDualPivotalIso, Iso.trans_hom, Iso.rightAdjointMate_hom, Iso.symm_hom,
    Category.assoc, iteratedDualRightDualIso_hom_naturality,
    pivotalIsoApp_hom_naturality_assoc]
  rw [← comp_rightAdjointMate_assoc, h, comp_rightAdjointMate, Category.assoc]

/-- The full turn from one member of a fixed parity class to the next. -/
private noncomputable def parityStep (r k : ℤ) (X : C) :
    iteratedDual (r + 2 * k) X ≅ iteratedDual (r + 2 * (k + 1)) X :=
  iteratedDualPivotalIso (r + 2 * k) X ≪≫
    eqToIso (congrArg (fun n ↦ iteratedDual n X) (by omega))

/-- Transport in a fixed parity class, starting from its index-zero representative. -/
private noncomputable def parityFromZero (r : ℤ) (X : C) (k : ℤ) :
    iteratedDual (r + 2 * (0 : ℤ)) X ≅ iteratedDual (r + 2 * k) X :=
  k.inductionOn' 0 (Iso.refl _)
    (fun j _ e ↦ e ≪≫ parityStep r j X)
    (fun j _ e ↦ e ≪≫ eqToIso (congrArg (fun i ↦ iteratedDual (r + 2 * i) X)
      (show j = (j - 1) + 1 by omega)) ≪≫ (parityStep r (j - 1) X).symm)

private theorem parityFromZero_succ (r k : ℤ) (X : C) :
    parityFromZero r X (k + 1) = parityFromZero r X k ≪≫ parityStep r k X := by
  by_cases hk : 0 ≤ k
  · unfold parityFromZero
    rw [Int.inductionOn'_add_one hk]
  · have h : k + 1 ≤ 0 := by omega
    have hstep : parityFromZero r X ((k + 1) - 1) =
        parityFromZero r X (k + 1) ≪≫ eqToIso (congrArg (fun i ↦ iteratedDual (r + 2 * i) X)
          (show k + 1 = ((k + 1) - 1) + 1 by omega)) ≪≫ (parityStep r ((k + 1) - 1) X).symm := by
      unfold parityFromZero
      rw [Int.inductionOn'_sub_one h]
    -- The predecessor index occurs in the types of the comparisons in this equation.
    rw! [show k + 1 - 1 = k by omega] at hstep
    rw [hstep]
    simp [Iso.trans_assoc]

/-- Evaluate the transport at a specified representative and integer index. -/
private noncomputable def parityIsoAt (n r k : ℤ) (h : r + 2 * k = n) (X : C) :
    iteratedDual n X ≅ iteratedDual r X :=
  eqToIso (congrArg (fun m ↦ iteratedDual m X) h.symm) ≪≫
    (parityFromZero r X k).symm ≪≫ eqToIso (by simp)

private theorem parityIsoAt_zero_index (r : ℤ) (X : C) :
    parityIsoAt r r 0 (by simp) X = Iso.refl _ := by
  simp [parityIsoAt, parityFromZero, Int.inductionOn'_self]

/-- The comparison from the iterated dual at an integer level to its parity representative,
evaluated at level zero or one. The comparison to the representative composes positive
full turns when the level is below it, and inverse turns when the level is above it. -/
noncomputable def iteratedDualParityIso (n : ℤ) (X : C) :
    iteratedDual n X ≅ iteratedDual (n : ZMod 2).val X :=
  parityIsoAt n (n : ZMod 2).val (n / 2)
    (by rw [ZMod.val_intCast]; exact Int.emod_add_mul_ediv n 2) X

@[simp]
theorem iteratedDualParityIso_zero (X : C) : iteratedDualParityIso 0 X = Iso.refl X :=
  parityIsoAt_zero_index 0 X

@[simp]
theorem iteratedDualParityIso_one (X : C) : iteratedDualParityIso 1 X = Iso.refl (Xᘁ : C) :=
  parityIsoAt_zero_index 1 X

private theorem parityIsoAt_congr {n r s k l : ℤ} (hr : r = s) (hk : k = l)
    (h : r + 2 * k = n) (h' : s + 2 * l = n) (X : C) :
    parityIsoAt n r k h X ≪≫ eqToIso (congrArg (fun m ↦ iteratedDual m X) hr) =
      parityIsoAt n s l h' X := by
  subst s l
  simp

private theorem parityIsoAt_succ (n r k : ℤ) (h : r + 2 * k = n)
    (h' : r + 2 * (k + 1) = n + 1 + 1) (X : C) :
    iteratedDualPivotalIso n X ≪≫ parityIsoAt (n + 1 + 1) r (k + 1) h' X =
      parityIsoAt n r k h X := by
  subst n
  rw [parityIsoAt, parityIsoAt, parityFromZero_succ, Iso.trans_symm, parityStep, Iso.trans_symm]
  simp [← Iso.trans_assoc]

/-- A full turn followed by parity reduction is the original parity reduction, with the
canonical transport between the two identical parity representatives. -/
theorem iteratedDualPivotalIso_trans_parityIso (n : ℤ) (X : C) :
    iteratedDualPivotalIso n X ≪≫ iteratedDualParityIso (n + 1 + 1) X =
      iteratedDualParityIso n X ≪≫ eqToIso (congrArg
        (fun p : ZMod 2 ↦ iteratedDual p.val X) (ZMod.intCast_add_one_add_one n).symm) := by
  have hdiv : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  have hcast := congrArg (fun p : ZMod 2 ↦ (p.val : ℤ)) (ZMod.intCast_add_one_add_one n)
  have hnextLevel : (↑(n : ZMod 2).val : ℤ) + 2 * (n / 2 + 1) = n + 1 + 1 := by
    rw [ZMod.val_intCast]
    omega
  let e := eqToIso (congrArg (fun m ↦ iteratedDual m X) hcast)
  have hnext := parityIsoAt_congr hcast hdiv
    (by rw [ZMod.val_intCast]; exact Int.emod_add_mul_ediv (n + 1 + 1) 2) hnextLevel X
  calc
    _ = (iteratedDualPivotalIso n X ≪≫ iteratedDualParityIso (n + 1 + 1) X ≪≫ e) ≪≫
        e.symm := by
      rw [← Iso.trans_assoc (iteratedDualPivotalIso n X), Iso.trans_assoc,
        Iso.self_symm_id, Iso.trans_refl]
    _ = (iteratedDualPivotalIso n X ≪≫
        parityIsoAt (n + 1 + 1) (n : ZMod 2).val (n / 2 + 1) hnextLevel X) ≪≫ e.symm :=
      congrArg (fun t ↦ (iteratedDualPivotalIso n X ≪≫ t) ≪≫ e.symm) hnext
    _ = _ := congrArg (· ≪≫ e.symm)
      (parityIsoAt_succ n _ _ (by rw [ZMod.val_intCast]; omega) hnextLevel X)

/-- The level-two reduction is the inverse of the chosen pivotal isomorphism on the strand. -/
@[simp]
theorem iteratedDualParityIso_two (X : C) :
    iteratedDualParityIso 2 X = (pivotalIsoApp X).symm := by
  have h : pivotalIsoApp X ≪≫ iteratedDualParityIso 2 X = Iso.refl X := by
    have h := iteratedDualPivotalIso_trans_parityIso 0 X
    rw [iteratedDualPivotalIso_zero, iteratedDualParityIso_zero] at h
    exact h.trans ((Iso.refl_trans _).trans (eqToIso_refl _))
  exact Iso.ext ((pivotalIsoApp X).hom_comp_eq_id.mp (congrArg Iso.hom h))

end TauCeti
