/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Sigma
public import Mathlib.Order.SuccPred.Basic
public import Mathlib.Order.Bounds.Basic

/-!
# Disjoint sums of orders with predecessors and meets

In a disjoint sum every predecessor stays in its own summand. After adjoining a bottom
element, two elements of different summands have a meet, namely the new bottom. Thus a
family of trees ordered by ancestry can be joined at a new common root.
-/

public section

variable {ι : Type*} {α : ι → Type*}

namespace Sigma

open Order

variable [∀ i, Preorder (α i)] [∀ i, PredOrder (α i)]

/-- The predecessor order on a disjoint sum is computed in each summand. -/
instance predOrder : PredOrder (Σ i, α i) where
  pred x := ⟨x.1, pred x.2⟩
  pred_le x := Sigma.mk_le_mk_iff.mpr (pred_le _)
  min_of_le_pred := by
    rintro _ h _ ⟨i, a, b, hab⟩
    exact Sigma.mk_le_mk_iff.mpr (min_of_le_pred ((Sigma.mk_le_mk_iff (α := α) (i := i)).mp h) hab)
  le_pred_of_lt := by
    rintro _ _ ⟨i, a, b, h⟩
    exact Sigma.mk_le_mk_iff.mpr (le_pred_of_lt h)

@[simp] theorem pred_mk (i : ι) (x : α i) :
    pred (Sigma.mk i x) = Sigma.mk i (pred x) := (rfl)

end Sigma

namespace WithBot

/-- Points in distinct summands have no common lower bound except the new bottom. -/
theorem isGLB_pair_coe_sigmaMk_of_ne [∀ i, Preorder (α i)] {i j : ι}
    (h : i ≠ j) (a : α i) (b : α j) :
    IsGLB {(↑(Sigma.mk i a) : WithBot (Σ i, α i)), ↑(Sigma.mk j b)} ⊥ := by
  simp only [isGLB_iff_le_iff, mem_lowerBounds, Set.forall_mem_insert, Set.forall_mem_singleton]
  intro z
  induction z using WithBot.recBotCoe with
  | bot => simp
  | coe z =>
    simp only [WithBot.coe_le_coe, WithBot.not_coe_le_bot, false_iff]
    rintro ⟨ha, hb⟩
    exact h ((Sigma.le_def.mp ha).choose.symm.trans (Sigma.le_def.mp hb).choose)

variable [∀ i, SemilatticeInf (α i)]

/-- Within a summand the old meet remains the greatest lower bound. -/
theorem isGLB_pair_coe_sigmaMk (i : ι) (a b : α i) :
    IsGLB {(↑(Sigma.mk i a) : WithBot (Σ i, α i)), ↑(Sigma.mk i b)} ↑(Sigma.mk i (a ⊓ b)) := by
  simp only [isGLB_iff_le_iff, mem_lowerBounds, Set.forall_mem_insert, Set.forall_mem_singleton]
  intro z
  induction z using WithBot.recBotCoe with
  | bot => simp
  | coe z =>
    obtain ⟨k, c⟩ := z
    by_cases hk : k = i
    · subst k
      simp
    · simp [Sigma.le_def, hk]

/-- Adjoining a common bottom to a disjoint sum of meet semilattices gives all binary meets. -/
theorem exists_isGLB_pair_sigma (x y : WithBot (Σ i, α i)) : ∃ z, IsGLB {x, y} z := by
  induction x using WithBot.recBotCoe with
  | bot => exact ⟨⊥, by simp [isGLB_iff_le_iff]⟩
  | coe x =>
    induction y using WithBot.recBotCoe with
    | bot => exact ⟨⊥, by simp [isGLB_iff_le_iff]⟩
    | coe y =>
      obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := y
      by_cases h : i = j
      · subst j
        exact ⟨_, isGLB_pair_coe_sigmaMk i a b⟩
      · exact ⟨_, isGLB_pair_coe_sigmaMk_of_ne h a b⟩

/-- In a disjoint sum with a new bottom the meet is the old meet within a summand,
and bottom across distinct summands. -/
noncomputable instance semilatticeInfSigma : SemilatticeInf (WithBot (Σ i, α i)) :=
  SemilatticeInf.ofIsGLB (fun x y ↦ (exists_isGLB_pair_sigma x y).choose)
    fun x y ↦ (exists_isGLB_pair_sigma x y).choose_spec

@[simp] theorem coe_sigmaMk_inf_coe_sigmaMk (i : ι) (a b : α i) :
    (↑(Sigma.mk i a) ⊓ ↑(Sigma.mk i b) : WithBot (Σ i, α i)) = ↑(Sigma.mk i (a ⊓ b)) :=
  isGLB_pair.unique (isGLB_pair_coe_sigmaMk i a b)

@[simp] theorem coe_sigmaMk_inf_coe_sigmaMk_of_ne {i j : ι} (h : i ≠ j) (a : α i) (b : α j) :
    (↑(Sigma.mk i a) ⊓ ↑(Sigma.mk j b) : WithBot (Σ i, α i)) = ⊥ :=
  isGLB_pair.unique (isGLB_pair_coe_sigmaMk_of_ne h a b)

end WithBot
