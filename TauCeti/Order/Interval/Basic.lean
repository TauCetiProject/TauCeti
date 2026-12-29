/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Basic

/-!
# Nonempty closed intervals

This file adds basic facts to Mathlib's `NonemptyInterval α`, the type of nonempty closed intervals
of `α` ordered by inclusion.

Membership in a `NonemptyInterval α` is given by `s.fst ≤ a ∧ a ≤ s.snd`. When those endpoint
comparisons are decidable, membership is decidable as well.

## Main declarations

* `NonemptyInterval.decidableMem`: membership is decidable when the endpoint comparisons are.
* `NonemptyInterval.pure_fst_le`, `NonemptyInterval.pure_snd_le`: the one-point intervals at the two
  ends of an interval lie in it.
* `NonemptyInterval.sndHom`: the greatest element of an interval, as a monotone map.
* `NonemptyInterval.fst_top`, `NonemptyInterval.snd_top`: the endpoints of the greatest interval.
* `NonemptyInterval.ne_top_iff`: an interval of a bounded order is not `[⊥, ⊤]` exactly when one of
  its endpoints is not the corresponding bound.
* `OrderIso.nonemptyInterval`: an order isomorphism induces one of the posets of intervals.
-/

public section

namespace NonemptyInterval

/-- Membership in a nonempty closed interval is decidable when the endpoint comparisons are. -/
instance decidableMem {α : Type*} [Preorder α] {a : α} {s : NonemptyInterval α}
    [Decidable (s.fst ≤ a)] [Decidable (a ≤ s.snd)] : Decidable (a ∈ s) :=
  decidable_of_iff' (s.fst ≤ a ∧ a ≤ s.snd) mem_def

variable {α : Type*} [Preorder α]

/-- The one-point interval at the lower end of an interval lies in it. -/
theorem pure_fst_le (s : NonemptyInterval α) : pure s.fst ≤ s :=
  le_def.2 ⟨le_rfl, s.fst_le_snd⟩

/-- The one-point interval at the upper end of an interval lies in it. -/
theorem pure_snd_le (s : NonemptyInterval α) : pure s.snd ≤ s :=
  le_def.2 ⟨s.fst_le_snd, le_rfl⟩

variable (α) in
/-- The greatest element of a nonempty closed interval, as a monotone map. -/
@[expose, simps]
def sndHom : NonemptyInterval α →o α where
  toFun I := I.snd
  monotone' _ _ h := h.2

@[simp]
lemma fst_top [BoundedOrder α] : (⊤ : NonemptyInterval α).fst = ⊥ := rfl

@[simp]
lemma snd_top [BoundedOrder α] : (⊤ : NonemptyInterval α).snd = ⊤ := rfl

/-- An interval of a bounded order is not `[⊥, ⊤]` exactly when its least element is not `⊥` or its
greatest element is not `⊤`. -/
lemma ne_top_iff [BoundedOrder α] {I : NonemptyInterval α} :
    I ≠ ⊤ ↔ I.fst ≠ ⊥ ∨ I.snd ≠ ⊤ := by
  simp [NonemptyInterval.ext_iff, Prod.ext_iff, imp_iff_not_or]

end NonemptyInterval

namespace OrderIso

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- An order isomorphism induces an order isomorphism of the nonempty closed intervals. -/
def nonemptyInterval (e : α ≃o β) : NonemptyInterval α ≃o NonemptyInterval β where
  toFun := .map (OrderHom.ofClass e)
  invFun := .map (OrderHom.ofClass e.symm)
  left_inv I := by ext <;> simp
  right_inv I := by ext <;> simp
  map_rel_iff' := by simp [NonemptyInterval.le_def]

@[simp]
lemma nonemptyInterval_apply (e : α ≃o β) (I : NonemptyInterval α) :
    e.nonemptyInterval I = I.map (OrderHom.ofClass e) := (rfl)

@[simp]
lemma nonemptyInterval_symm (e : α ≃o β) : e.nonemptyInterval.symm = e.symm.nonemptyInterval :=
  (rfl)

@[simp]
lemma nonemptyInterval_refl : (OrderIso.refl α).nonemptyInterval = .refl _ := (rfl)

@[simp]
lemma nonemptyInterval_trans (e : α ≃o β) (e' : β ≃o γ) :
    (e.trans e').nonemptyInterval = e.nonemptyInterval.trans e'.nonemptyInterval := (rfl)

end OrderIso
