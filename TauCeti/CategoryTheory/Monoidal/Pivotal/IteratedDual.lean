/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.IteratedDual
import TauCeti.Data.ZMod.IntCast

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

/-- At a nonnegative winding level the full turn is the pivotal map on the iterated right dual. -/
@[simp]
theorem iteratedDualPivotalIso_natCast (n : ℕ) (X : C) :
    iteratedDualPivotalIso (n : ℤ) X = pivotalIsoApp (iteratedRightDual n X) := by
  have h₁ : iteratedDualRightDualIso ((n : ℤ) + 1) X = Iso.refl _ :=
    iteratedDualRightDualIso_natCast (n + 1) X
  unfold iteratedDualPivotalIso
  rw [iteratedDualRightDualIso_natCast, h₁]
  -- The integer successor levels compute to the corresponding iterated right duals.
  change pivotalIsoApp (iteratedRightDual n X) ≪≫
    (Iso.refl ((iteratedRightDual n X)ᘁ : C)).symm.rightAdjointMate ≪≫ Iso.refl _ = _
  ext
  simp

@[simp]
theorem iteratedDualPivotalIso_zero (X : C) :
    iteratedDualPivotalIso 0 X = pivotalIsoApp X :=
  iteratedDualPivotalIso_natCast 0 X

/-- The full-turn map commutes with isomorphisms of the generating object. -/
@[reassoc]
theorem iteratedDualPivotalIso_hom_naturality (n : ℤ) {X Y : C} (e : X ≅ Y) :
    (iteratedDualPivotalIso n X).hom ≫ (iteratedDualMapIso (n + 1 + 1) e).hom =
      (iteratedDualMapIso n e).hom ≫ (iteratedDualPivotalIso n Y).hom := by
  have naturality := iteratedDualRightDualIso_hom_naturality n e.symm
  simp only [iteratedDualMapIso_symm, Iso.symm_hom, Iso.symm_inv] at naturality
  have h : (iteratedDualMapIso (n + 1) e).inv ≫ (iteratedDualRightDualIso n X).inv =
      (iteratedDualRightDualIso n Y).inv ≫ (iteratedDualMapIso n e).homᘁ :=
    (CommSq.horiz_inv ⟨naturality⟩).w.symm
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
      (Int.sub_add_cancel j 1).symm) ≪≫ (parityStep r (j - 1) X).symm)

private theorem parityFromZero_succ (r k : ℤ) (X : C) :
    parityFromZero r X (k + 1) = parityFromZero r X k ≪≫ parityStep r k X := by
  by_cases hk : 0 ≤ k
  · unfold parityFromZero
    rw [Int.inductionOn'_add_one hk]
  · have h : k + 1 ≤ 0 := by omega
    have hstep : parityFromZero r X ((k + 1) - 1) =
        parityFromZero r X (k + 1) ≪≫ eqToIso (congrArg (fun i ↦ iteratedDual (r + 2 * i) X)
          (Int.sub_add_cancel (k + 1) 1).symm) ≪≫ (parityStep r ((k + 1) - 1) X).symm := by
      unfold parityFromZero
      rw [Int.inductionOn'_sub_one h]
    -- The predecessor index occurs in the types of the comparisons in this equation.
    rw! [show k + 1 - 1 = k by omega] at hstep
    rw [hstep]
    simp [Iso.trans_assoc]

private theorem parityStep_hom_naturality (r k : ℤ) {X Y : C} (e : X ≅ Y) :
    (parityStep r k X).hom ≫ (iteratedDualMapIso (r + 2 * (k + 1)) e).hom =
      (iteratedDualMapIso (r + 2 * k) e).hom ≫ (parityStep r k Y).hom := by
  simp only [parityStep, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [← eqToHom_iso_hom_naturality (fun n ↦ iteratedDualMapIso n e) (by omega),
    iteratedDualPivotalIso_hom_naturality_assoc]

private theorem parityFromZero_hom_naturality (r k : ℤ) {X Y : C} (e : X ≅ Y) :
    (parityFromZero r X k).hom ≫ (iteratedDualMapIso (r + 2 * k) e).hom =
      (iteratedDualMapIso (r + 2 * 0) e).hom ≫ (parityFromZero r Y k).hom := by
  induction k using Int.inductionOn' (b := 0) with
  | zero => simp [parityFromZero, Int.inductionOn'_self]
  | succ j _ ih =>
    simp only [parityFromZero_succ, Iso.trans_hom, Category.assoc]
    rw [parityStep_hom_naturality, reassoc_of% ih]
  | pred j _ ih =>
    have h : (parityFromZero r X (j - 1 + 1)).hom ≫
          (iteratedDualMapIso (r + 2 * (j - 1 + 1)) e).hom =
        (iteratedDualMapIso (r + 2 * 0) e).hom ≫ (parityFromZero r Y (j - 1 + 1)).hom := by
      rw! [Int.sub_add_cancel]
      exact ih
    apply (Iso.cancel_iso_hom_right _ _ (parityStep r (j - 1) Y)).mp
    simpa only [parityFromZero_succ, Iso.trans_hom, Category.assoc,
      parityStep_hom_naturality] using h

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
    (by simpa using ZMod.val_add_intCast_add_mul_ediv n (0 : ZMod 2)) X

/-- Parity reduction commutes with isomorphisms of the generating object. -/
@[reassoc]
theorem iteratedDualParityIso_hom_naturality (n : ℤ) {X Y : C} (e : X ≅ Y) :
    (iteratedDualParityIso n X).hom ≫ (iteratedDualMapIso (n : ZMod 2).val e).hom =
      (iteratedDualMapIso n e).hom ≫ (iteratedDualParityIso n Y).hom := by
  let r : ℤ := (n : ZMod 2).val
  let k := n / 2
  have hlevel : r + 2 * k = n := by
    simpa [r, k] using ZMod.val_add_intCast_add_mul_ediv n (0 : ZMod 2)
  have hinv : (parityFromZero r X k).inv ≫ (iteratedDualMapIso (r + 2 * 0) e).hom =
      (iteratedDualMapIso (r + 2 * k) e).hom ≫ (parityFromZero r Y k).inv :=
    (CommSq.horiz_inv ⟨parityFromZero_hom_naturality r k e⟩).w
  -- Both reductions use the same representative and transport index.
  change (parityIsoAt n r k hlevel X).hom ≫ _ = _ ≫ (parityIsoAt n r k hlevel Y).hom
  simp only [parityIsoAt, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
  rw [← eqToHom_iso_hom_naturality (fun m ↦ iteratedDualMapIso m e)
    (show r + 2 * 0 = r by simp), reassoc_of% hinv,
    eqToHom_iso_hom_naturality_assoc (fun m ↦ iteratedDualMapIso m e) hlevel.symm]

@[simp]
theorem iteratedDualParityIso_zero (X : C) : iteratedDualParityIso 0 X = Iso.refl X :=
  -- Both the residue and the quotient of zero by two compute to zero.
  parityIsoAt_zero_index 0 X

@[simp]
theorem iteratedDualParityIso_one (X : C) : iteratedDualParityIso 1 X = Iso.refl (Xᘁ : C) :=
  -- The residue of one is one, and its quotient by two is zero.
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
theorem iteratedDualPivotalIso_trans_iteratedDualParityIso (n : ℤ) (X : C) :
    iteratedDualPivotalIso n X ≪≫ iteratedDualParityIso (n + 1 + 1) X =
      iteratedDualParityIso n X ≪≫ eqToIso (congrArg (fun m : ℤ ↦ iteratedDual m X) (by
        simp only [ZMod.val_intCast]
        omega)) := by
  have hdiv : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  have hcast : (↑((n + 1 + 1 : ℤ) : ZMod 2).val : ℤ) = ↑(n : ZMod 2).val := by
    simp only [ZMod.val_intCast]
    omega
  have hlevel : (↑(n : ZMod 2).val : ℤ) + 2 * (n / 2) = n := by
    simpa using ZMod.val_add_intCast_add_mul_ediv n (0 : ZMod 2)
  have hnextLevel : (↑(n : ZMod 2).val : ℤ) + 2 * (n / 2 + 1) = n + 1 + 1 := by omega
  let e := eqToIso (congrArg (fun m ↦ iteratedDual m X) hcast)
  have hnext := parityIsoAt_congr hcast hdiv
    (by simpa using ZMod.val_add_intCast_add_mul_ediv (n + 1 + 1) (0 : ZMod 2)) hnextLevel X
  calc
    _ = (iteratedDualPivotalIso n X ≪≫ iteratedDualParityIso (n + 1 + 1) X ≪≫ e) ≪≫
        e.symm := by
      rw [← Iso.trans_assoc (iteratedDualPivotalIso n X), Iso.trans_assoc,
        Iso.self_symm_id, Iso.trans_refl]
    _ = (iteratedDualPivotalIso n X ≪≫
        parityIsoAt (n + 1 + 1) (n : ZMod 2).val (n / 2 + 1) hnextLevel X) ≪≫ e.symm :=
      congrArg (fun t ↦ (iteratedDualPivotalIso n X ≪≫ t) ≪≫ e.symm) hnext
    -- The remaining transport is along the reverse equality of representatives.
    _ = _ := congrArg (· ≪≫ e.symm)
      (parityIsoAt_succ n _ _ hlevel hnextLevel X)

/-- The level-two reduction is the inverse of the chosen pivotal isomorphism on the strand. -/
@[simp]
theorem iteratedDualParityIso_two (X : C) :
    iteratedDualParityIso 2 X = (pivotalIsoApp X).symm := by
  have h : pivotalIsoApp X ≪≫ iteratedDualParityIso 2 X = Iso.refl X := by
    have h := iteratedDualPivotalIso_trans_iteratedDualParityIso 0 X
    rw [iteratedDualPivotalIso_zero, iteratedDualParityIso_zero] at h
    -- At level zero the successor level computes to two, whose representative is zero.
    exact h.trans ((Iso.refl_trans _).trans (eqToIso_refl _))
  exact Iso.ext ((pivotalIsoApp X).hom_comp_eq_id.mp (congrArg Iso.hom h))

end TauCeti
