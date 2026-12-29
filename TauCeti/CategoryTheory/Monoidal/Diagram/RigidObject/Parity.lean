/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Evaluation
public import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Substitution
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic

/-!
# Pivotal reduction of winding words

In a pivotal category, a full turn changes a strand's integer level by two. Its interpretation
is the pivotal isomorphism followed by the comparisons for the two changes of level. This gives
a comparison from every winding level to its representative at level zero or one. Tensoring
these comparisons reduces a whole boundary word, and conjugation transports maps between
arbitrary evaluated boundaries via `CategoryTheory.Iso.homCongr`. At the level of words,
reduction commutes with substitution.

The construction uses the integer-level convention of `WindingWord` and the pivotal
isomorphism convention of `PivotalCategory`.
-/

public section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Pivotal

variable [RigidCategory C] [PivotalCategory C]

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
    rw [← cancel_epi (iteratedDualRightDualIso n Y).hom, ← cancel_mono
      (iteratedDualRightDualIso n X).hom]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] using
      congrArg (· ≫ (iteratedDualRightDualIso n X).inv ≫
        (iteratedDualRightDualIso n X).hom) naturality
  simp only [iteratedDualPivotalIso, Iso.trans_hom, Iso.rightAdjointMate_hom, Iso.symm_hom,
    Category.assoc, iteratedDualRightDualIso_hom_naturality,
    pivotalIsoApp_hom_naturality_assoc]
  rw [← comp_rightAdjointMate_assoc, h, comp_rightAdjointMate, Category.assoc]

/-- The full turn from one member of a fixed parity class to the next. -/
private noncomputable def parityStep (r k : ℤ) (X : C) :
    iteratedDual (r + 2 * k) X ≅ iteratedDual (r + 2 * (k + 1)) X :=
  iteratedDualPivotalIso (r + 2 * k) X ≪≫
    eqToIso (congrArg (fun n ↦ iteratedDual n X) (by omega))

/-- Transport from the representative of a parity class along its nonnegative indices. -/
private noncomputable def parityFromZeroNat (r : ℤ) (X : C) :
    (k : ℕ) → iteratedDual (r + 2 * (0 : ℤ)) X ≅ iteratedDual (r + 2 * (k : ℤ)) X
  | 0 => Iso.refl _
  | k + 1 => parityFromZeroNat r X k ≪≫ parityStep r k X

/-- Transport from the representative of a parity class along its negative indices. -/
private noncomputable def parityFromZeroNegSucc (r : ℤ) (X : C) :
    (k : ℕ) → iteratedDual (r + 2 * (0 : ℤ)) X ≅ iteratedDual (r + 2 * Int.negSucc k) X
  | 0 => (parityStep r (.negSucc 0) X).symm
  | k + 1 => parityFromZeroNegSucc r X k ≪≫ (parityStep r (.negSucc (k + 1)) X).symm

/-- Transport in a fixed parity class, starting from its index-zero representative. -/
private noncomputable def parityFromZero (r : ℤ) (X : C) :
    (k : ℤ) → iteratedDual (r + 2 * (0 : ℤ)) X ≅ iteratedDual (r + 2 * k) X
  | .ofNat k => parityFromZeroNat r X k
  | .negSucc k => parityFromZeroNegSucc r X k

private theorem parityFromZero_succ (r k : ℤ) (X : C) :
    parityFromZero r X (k + 1) = parityFromZero r X k ≪≫ parityStep r k X := by
  cases k with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero => simp [parityFromZero, parityFromZeroNat, parityFromZeroNegSucc]
    | succ k =>
      -- Adding one to a negative successor computes to the previous negative index.
      change parityFromZeroNegSucc r X k =
        (parityFromZeroNegSucc r X k ≪≫ (parityStep r (.negSucc (k + 1)) X).symm) ≪≫ _
      simp [Iso.trans_assoc]

private theorem parity_level (n : ℤ) :
    (↑(n : ZMod 2).val : ℤ) + 2 * (n / 2) = n := by
  rw [ZMod.val_intCast]
  exact Int.emod_add_mul_ediv n 2

/-- Evaluate the transport at a specified representative and integer index. -/
private noncomputable def parityIsoAt (n r k : ℤ) (h : r + 2 * k = n) (X : C) :
    iteratedDual n X ≅ iteratedDual r X :=
  eqToIso (congrArg (fun m ↦ iteratedDual m X) h.symm) ≪≫
    (parityFromZero r X k).symm ≪≫ eqToIso (by simp)

private theorem parityIsoAt_zero_index (r : ℤ) (X : C) :
    parityIsoAt r r 0 (by simp) X = Iso.refl _ := by
  simp [parityIsoAt, parityFromZero, parityFromZeroNat]

/-- The comparison from the iterated dual at an integer level to its parity representative,
evaluated at level zero or one. The comparison to the representative composes positive
full turns when the level is below it, and inverse turns when the level is above it. -/
noncomputable def iteratedDualParityIso (n : ℤ) (X : C) :
    iteratedDual n X ≅ iteratedDual (n : ZMod 2).val X :=
  parityIsoAt n (n : ZMod 2).val (n / 2) (parity_level n) X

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

private theorem parity_cast_add_two (n : ℤ) :
    ((n + 1 + 1 : ℤ) : ZMod 2) = n := by
  rw [ZMod.intCast_eq_intCast_iff']
  omega

/-- A full turn followed by parity reduction is the original parity reduction, with the
canonical transport between the two identical parity representatives. -/
theorem iteratedDualPivotalIso_trans_parityIso (n : ℤ) (X : C) :
    iteratedDualPivotalIso n X ≪≫ iteratedDualParityIso (n + 1 + 1) X =
      iteratedDualParityIso n X ≪≫ eqToIso (congrArg
        (fun p : ZMod 2 ↦ iteratedDual p.val X) (by rw [ZMod.intCast_eq_intCast_iff']; omega)) := by
  have hdiv : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  have hcast := congrArg (fun p : ZMod 2 ↦ (p.val : ℤ)) (parity_cast_add_two n)
  have hnextLevel : (↑(n : ZMod 2).val : ℤ) + 2 * (n / 2 + 1) = n + 1 + 1 := by
    have := parity_level n
    omega
  let e := eqToIso (congrArg (fun m ↦ iteratedDual m X) hcast)
  have hnext := parityIsoAt_congr hcast hdiv (parity_level (n + 1 + 1)) hnextLevel X
  calc
    _ = (iteratedDualPivotalIso n X ≪≫ iteratedDualParityIso (n + 1 + 1) X ≪≫ e) ≪≫
        e.symm := by
      rw [← Iso.trans_assoc (iteratedDualPivotalIso n X), Iso.trans_assoc,
        Iso.self_symm_id, Iso.trans_refl]
    _ = (iteratedDualPivotalIso n X ≪≫
        parityIsoAt (n + 1 + 1) (n : ZMod 2).val (n / 2 + 1) hnextLevel X) ≪≫ e.symm :=
      congrArg (fun t ↦ (iteratedDualPivotalIso n X ≪≫ t) ≪≫ e.symm) hnext
    _ = _ := congrArg (· ≪≫ e.symm) (parityIsoAt_succ n _ _ (parity_level n) hnextLevel X)

/-- The level-two reduction is the inverse of the chosen pivotal isomorphism on the strand. -/
@[simp]
theorem iteratedDualParityIso_two (X : C) :
    iteratedDualParityIso 2 X = (pivotalIsoApp X).symm := by
  have h : pivotalIsoApp X ≪≫ iteratedDualParityIso 2 X = Iso.refl X := by
    have h := iteratedDualPivotalIso_trans_parityIso 0 X
    rw [iteratedDualPivotalIso_zero, iteratedDualParityIso_zero] at h
    exact h.trans ((Iso.refl_trans _).trans (eqToIso_refl _))
  exact (Iso.symm_self_id_assoc (pivotalIsoApp X) (iteratedDualParityIso 2 X)).symm.trans
    ((congrArg ((pivotalIsoApp X).symm ≪≫ ·) h).trans (Iso.trans_refl (pivotalIsoApp X).symm))

end Pivotal

/-- Boundaries in the pivotal calculus carry a generator and a parity at each port. -/
abbrev ParityWord (α : Type w) := List (α × ZMod 2)

variable {α : Type w}

namespace ParityWord

/-- The dual of a parity word reverses its ports and switches every parity. -/
def dual (L : ParityWord α) : ParityWord α :=
  L.reverse.map fun p ↦ (p.1, p.2 + 1)

@[simp] theorem dual_nil : dual ([] : ParityWord α) = [] := (rfl)

@[simp] theorem dual_cons (p : α × ZMod 2) (L : ParityWord α) :
    dual (p :: L) = dual L ++ [(p.1, p.2 + 1)] := by
  simp [dual]

@[simp] theorem dual_append (L M : ParityWord α) : dual (L ++ M) = dual M ++ dual L := by
  simp [dual]

@[simp] theorem dual_dual (L : ParityWord α) : dual (dual L) = L := by
  have h : (1 + 1 : ZMod 2) = 0 := rfl
  simp [dual, List.map_reverse, List.map_map, Function.comp_def, add_assoc, h]

/-- Apply the dual operation according to the parity of a port. -/
def dualPow (p : ZMod 2) (L : ParityWord α) : ParityWord α :=
  if p = 0 then L else L.dual

@[simp] theorem dualPow_zero (L : ParityWord α) : dualPow 0 L = L := by
  simp [dualPow]

@[simp] theorem dualPow_one (L : ParityWord α) : dualPow 1 L = L.dual := by
  simp [dualPow]

variable {β : Type*}

/-- Substitute a parity word for each generator, dualizing the replacing word at odd ports. -/
def subst (f : α → ParityWord β) (L : ParityWord α) : ParityWord β :=
  L.flatMap fun p ↦ dualPow p.2 (f p.1)

@[simp] theorem subst_nil (f : α → ParityWord β) : subst f [] = [] := (rfl)

@[simp] theorem subst_cons (f : α → ParityWord β) (p : α × ZMod 2) (L : ParityWord α) :
    subst f (p :: L) = dualPow p.2 (f p.1) ++ subst f L := (rfl)

@[simp] theorem subst_append (f : α → ParityWord β) (L M : ParityWord α) :
    subst f (L ++ M) = subst f L ++ subst f M := by
  simp [subst]

end ParityWord

namespace WindingWord

/-- Reduce every port's integer level modulo two, preserving the order and labels of ports.
This computes on lists so that the reduction of a cons has the type of a cons in evaluation. -/
@[expose]
def toParity (L : WindingWord α) : ParityWord α :=
  L.map fun p ↦ (p.1, (p.2 : ZMod 2))

@[simp] theorem toParity_nil : toParity ([] : WindingWord α) = [] := (rfl)

@[simp] theorem toParity_cons (p : α × ℤ) (L : WindingWord α) :
    toParity (p :: L) = (p.1, (p.2 : ZMod 2)) :: toParity L := (rfl)

@[simp] theorem toParity_append (L M : WindingWord α) :
    toParity (L ++ M) = toParity L ++ toParity M := by simp [toParity]

@[simp] theorem length_toParity (L : WindingWord α) : L.toParity.length = L.length := by
  simp [toParity]

@[simp] theorem toParity_rightDual (L : WindingWord α) :
    toParity L.rightDual = ParityWord.dual (toParity L) := by
  induction L with
  | nil => simp
  | cons p L ih => simp [rightDual_cons, ih]

@[simp] theorem toParity_leftDual (L : WindingWord α) :
    toParity L.leftDual = ParityWord.dual (toParity L) := by
  have h : (-1 : ZMod 2) = 1 := rfl
  induction L with
  | nil => simp
  | cons p L ih => simp [leftDual_cons, ih, sub_eq_add_neg, h]

/-- Every parity word is the reduction of the winding word with levels zero and one. -/
theorem toParity_surjective : Function.Surjective (toParity (α := α)) := by
  intro L
  refine ⟨L.map (fun p ↦ (p.1, (p.2.val : ℤ))), ?_⟩
  simp [toParity, List.map_map, Function.comp_def]

/-- Shifting by an even number of levels leaves the parity at every port unchanged. -/
@[simp]
theorem toParity_shift_two_mul (k : ℤ) (L : WindingWord α) :
    toParity (shift (2 * k) L) = toParity L := by
  have h : ((2 : ℤ) : ZMod 2) = 0 := rfl
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [shift_cons, toParity_cons, Int.cast_add, Int.cast_mul, h, zero_mul, add_zero, ih]

/-- Taking any integer number of duals projects to the corresponding parity action. -/
@[simp]
theorem toParity_dualPow (n : ℤ) (L : WindingWord α) :
    toParity (dualPow n L) = ParityWord.dualPow n L.toParity := by
  have hcases : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
  rcases hcases (n : ZMod 2) with h | h
  · obtain ⟨k, hk⟩ := ZMod.intCast_eq_zero_iff_even.mp h
    have hn : n = 2 * k := by omega
    rw [h, ParityWord.dualPow_zero, hn, dualPow_two_mul, toParity_shift_two_mul]
  · obtain ⟨k, hk⟩ := ZMod.intCast_eq_one_iff_odd.mp h
    rw [h, ParityWord.dualPow_one, hk, dualPow_add_one, toParity_rightDual,
      dualPow_two_mul, toParity_shift_two_mul]

/-- Reducing after winding-word substitution agrees with substituting the parity reductions. -/
@[simp]
theorem toParity_subst {β : Type*} (f : α → WindingWord β) (L : WindingWord α) :
    toParity (subst f L) = ParityWord.subst (fun a ↦ (f a).toParity) L.toParity := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih]

end WindingWord

namespace ParityWord

variable [RightRigidCategory C]

/-- Evaluate a parity word by the ordered tensor product of the levels zero and one it
represents. Evaluation computes on cons so the comparison morphisms can be typed as tensor
products. -/
@[expose, implicit_reducible]
def eval (f : α → C) (L : ParityWord α) : C :=
  listTensor (fun p : α × ZMod 2 ↦ iteratedRightDual p.2.val (f p.1)) L

@[simp] theorem eval_nil (f : α → C) : eval f [] = 𝟙_ C := (rfl)

@[simp] theorem eval_cons (f : α → C) (p : α × ZMod 2) (L : ParityWord α) :
    eval f (p :: L) = iteratedRightDual p.2.val (f p.1) ⊗ eval f L := (rfl)

/-- The tensor comparison for concatenation of evaluated parity words. -/
def evalAppendIso (f : α → C) (L M : ParityWord α) :
    eval f (L ++ M) ≅ eval f L ⊗ eval f M :=
  listTensorAppendIso _ L M

@[simp] theorem evalAppendIso_nil (f : α → C) (M : ParityWord α) :
    evalAppendIso f [] M = (λ_ (eval f M)).symm :=
  listTensorAppendIso_nil _ M

@[simp] theorem evalAppendIso_cons (f : α → C) (p : α × ZMod 2) (L M : ParityWord α) :
    evalAppendIso f (p :: L) M =
      whiskerLeftIso (iteratedRightDual p.2.val (f p.1)) (evalAppendIso f L M) ≪≫
        (α_ _ _ _).symm :=
  listTensorAppendIso_cons _ p L M

end ParityWord

namespace WindingWord

variable [RigidCategory C] [PivotalCategory C]

/-- The ordered tensor of the pivotal reductions of the individual winding levels. -/
noncomputable def evalParityIso (f : α → C) :
    (L : WindingWord α) → eval f L ≅ ParityWord.eval f L.toParity
  | [] => Iso.refl _
  | p :: L => iteratedDualParityIso p.2 (f p.1) ⊗ᵢ evalParityIso f L

@[simp] theorem evalParityIso_nil (f : α → C) :
    evalParityIso f [] = Iso.refl (𝟙_ C) := (rfl)

/-- Parity reduction on the first port tensors with parity reduction on the remaining ports. -/
@[simp] theorem evalParityIso_cons (f : α → C) (p : α × ℤ) (L : WindingWord α) :
    evalParityIso f (p :: L) = iteratedDualParityIso p.2 (f p.1) ⊗ᵢ evalParityIso f L :=
  (rfl)

/-- Parity reduction commutes with the tensor comparison for concatenation. -/
theorem evalParityIso_trans_evalAppendIso (f : α → C) (L M : WindingWord α) :
    evalParityIso f (L ++ M) ≪≫
        eqToIso (congrArg (ParityWord.eval f) (toParity_append L M)) ≪≫
        ParityWord.evalAppendIso f L.toParity M.toParity =
      evalAppendIso f L M ≪≫ (evalParityIso f L ⊗ᵢ evalParityIso f M) := by
  apply Iso.ext
  induction L with
  | nil =>
    rw [evalAppendIso_nil, evalParityIso_nil]
    -- The empty parity word is obtained by computing the map on the empty list.
    change (evalParityIso f M ≪≫ eqToIso rfl ≪≫ ParityWord.evalAppendIso f [] M.toParity).hom =
      ((λ_ (eval f M)).symm ≪≫ (Iso.refl (𝟙_ C) ⊗ᵢ evalParityIso f M)).hom
    simp [Iso.trans_hom]
  | cons p L ih =>
    simp only [List.cons_append, evalParityIso_cons, evalAppendIso_cons]
    let A := iteratedDual p.2 (f p.1)
    let B := iteratedRightDual (p.2 : ZMod 2).val (f p.1)
    let e : A ≅ B := iteratedDualParityIso p.2 (f p.1)
    -- Expose the tensor factors computed by evaluation on a cons, so that the
    -- transports and associators have syntactically matching types.
    change ((e ⊗ᵢ evalParityIso f (L ++ M)) ≪≫
        eqToIso (congrArg (B ⊗ ·) (congrArg (ParityWord.eval f) (toParity_append L M))) ≪≫
        ParityWord.evalAppendIso f ((p.1, (p.2 : ZMod 2)) :: toParity L) M.toParity).hom =
      (((A ◁ᵢ evalAppendIso f L M) ≪≫ (α_ A (eval f L) (eval f M)).symm) ≪≫
        ((e ⊗ᵢ evalParityIso f L) ⊗ᵢ evalParityIso f M)).hom
    simp only [ParityWord.evalAppendIso_cons, Iso.trans_hom, tensorIso_hom, eqToIso.hom,
      whiskerLeftIso_hom, Iso.symm_hom, Category.assoc] at ih ⊢
    rw [← whiskerLeft_eqToHom B (congrArg (ParityWord.eval f) (toParity_append L M)),
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [tensorHom_def_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc]
    monoidal

end WindingWord

namespace ParityWord

variable {β γ : Type*}

/-- Substitution commutes with the reversal and parity change of a dual boundary. -/
@[simp]
theorem subst_dual (f : α → ParityWord β) (L : ParityWord α) :
    subst f L.dual = (subst f L).dual := by
  obtain ⟨K, rfl⟩ := WindingWord.toParity_surjective L
  choose g hg using fun a ↦ WindingWord.toParity_surjective (f a)
  have h : (fun a ↦ (g a).toParity) = f := funext hg
  simpa only [WindingWord.toParity_subst,
    WindingWord.toParity_rightDual, h] using
      congrArg WindingWord.toParity (WindingWord.subst_rightDual g K)

/-- Substituting the original generator at parity zero is the identity. -/
@[simp]
theorem subst_self (L : ParityWord α) : subst (fun a ↦ [(a, 0)]) L = L := by
  obtain ⟨K, rfl⟩ := WindingWord.toParity_surjective L
  simpa only [WindingWord.toParity_subst, WindingWord.toParity_cons, Int.cast_zero,
    WindingWord.toParity_nil] using congrArg WindingWord.toParity (WindingWord.subst_self K)

/-- Successive parity substitutions compose by substituting in each replacement word. -/
@[simp]
theorem subst_subst (g : β → ParityWord γ) (f : α → ParityWord β) (L : ParityWord α) :
    subst g (subst f L) = subst (fun a ↦ subst g (f a)) L := by
  obtain ⟨K, rfl⟩ := WindingWord.toParity_surjective L
  choose f' hf using fun a ↦ WindingWord.toParity_surjective (f a)
  choose g' hg using fun b ↦ WindingWord.toParity_surjective (g b)
  have hf' : (fun a ↦ (f' a).toParity) = f := funext hf
  have hg' : (fun b ↦ (g' b).toParity) = g := funext hg
  simpa only [WindingWord.toParity_subst, hf', hg', hf] using
    congrArg WindingWord.toParity (WindingWord.subst_subst g' f' K)

end ParityWord

end TauCeti
