/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Vector.Basic
import TauCeti.Data.ZMod.FinEquiv

/-!
# Lists indexed by residues

For positive `n`, `TauCeti.zmodFunEquivList` identifies functions on `ZMod n` with lists of
length `n`. The inverse reads the entry at the least nonnegative representative.
-/

public section

namespace TauCeti

variable {α : Type*} {n : ℕ} [NeZero n]

/-- The functions on `ZMod n` are the lists of length `n`, through their values in residue
order. -/
def zmodFunEquivList (α : Type*) (n : ℕ) [NeZero n] :
    (ZMod n → α) ≃ {l : List α // l.length = n} :=
  (Equiv.arrowCongr (ZMod.finEquiv n).toEquiv.symm (.refl α)).trans (Equiv.vectorEquivFin α n).symm

/-- List the values in increasing order of representatives. -/
@[simp] theorem coe_zmodFunEquivList (F : ZMod n → α) :
    (zmodFunEquivList α n F).val = List.ofFn fun i : Fin n ↦ F (i : ℕ) := by
  simp only [← ZMod.finEquiv_apply]
  exact List.Vector.toList_ofFn _

/-- Recover a function value by indexing the list at the residue representative. -/
@[simp] theorem _root_.Subtype.zmodFunEquivList_symm_apply
    (l : {l : List α // l.length = n}) (x : ZMod n) :
    (zmodFunEquivList α n).symm l x = l.val[x.val]'(x.val_lt.trans_eq l.property.symm) := by
  obtain ⟨F, rfl⟩ := (zmodFunEquivList α n).surjective l
  simp

end TauCeti
