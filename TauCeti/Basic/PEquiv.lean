/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.PEquiv
public import Mathlib.Basic.Opposite

/-!
# Partial equivalences: composition, opposite types and subtypes

The composite `f.trans g` of partial equivalences sends `a` to `(f a).bind g`: to `none` when `f`
leaves `a` unmatched, and to `g b` when `f a = some b`.

A partial equivalence `f : α ≃. β` induces the partial equivalence `f.op : αᵒᵖ ≃. βᵒᵖ`, which acts
as `f` on the underlying elements. It is the partial bijection of vertices carried by the opposite
of a quiver with a partial translation: there arrows are reversed, and the vertices are relabelled
along `Opposite.op`.

An equivalence `e : {a // p a} ≃ β` is the partial equivalence `e.toPEquivOfSubtype : α ≃. β`
defined exactly on the points satisfying `p`; every point of `β` is matched.
-/

public section

namespace PEquiv

open Opposite

variable {α β γ : Type*}

/-- The partial equivalence `αᵒᵖ ≃. βᵒᵖ` which acts as `f` on the underlying elements. -/
protected def op (f : α ≃. β) : αᵒᵖ ≃. βᵒᵖ where
  toFun a := (f (unop a)).map op
  invFun b := (f.symm (unop b)).map op
  inv a b := by
    simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨unop b, (eq_some_iff f).1 hx, op_unop b⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨unop a, (eq_some_iff f).2 hy, op_unop a⟩

@[simp]
theorem op_apply (f : α ≃. β) (a : αᵒᵖ) : f.op a = (f (unop a)).map op :=
  (rfl)

/-- `f.op` sends `a` to `b` exactly when `f` sends `unop a` to `unop b`. -/
theorem op_eq_some (f : α ≃. β) {a : αᵒᵖ} {b : βᵒᵖ} :
    f.op a = some b ↔ f (unop a) = some (unop b) := by
  rw [op_apply, Option.map_eq_some_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · exact fun h ↦ ⟨unop b, h, op_unop b⟩

@[simp]
theorem symm_op (f : α ≃. β) : f.op.symm = f.symm.op :=
  (rfl)

@[simp]
theorem op_refl : (PEquiv.refl α).op = PEquiv.refl αᵒᵖ := by
  ext
  simp

@[simp]
theorem op_trans (f : α ≃. β) (g : β ≃. γ) : (f.trans g).op = f.op.trans g.op := by
  refine PEquiv.ext fun a ↦ Option.ext fun c ↦ ?_
  simp only [op_eq_some, trans_eq_some]
  exact ⟨fun ⟨b, hb, hc⟩ ↦ ⟨op b, hb, hc⟩, fun ⟨b, hb, hc⟩ ↦ ⟨unop b, hb, hc⟩⟩

@[simp]
theorem op_bot : (⊥ : α ≃. β).op = ⊥ := by
  ext
  simp

/-- The composite `f.trans g` sends `a` to `(f a).bind g`. -/
theorem trans_apply (f : α ≃. β) (g : β ≃. γ) (a : α) : f.trans g a = (f a).bind g :=
  (rfl)

/-- The composite `f.trans g` leaves unmatched every point that `f` leaves unmatched. -/
theorem trans_apply_of_eq_none (f : α ≃. β) (g : β ≃. γ) {a : α} (h : f a = none) :
    f.trans g a = none := by
  rw [trans_apply, h, Option.bind_none]

/-- The composite `f.trans g` sends a point that `f` sends to `b` to `g b`. -/
theorem trans_apply_of_eq_some (f : α ≃. β) (g : β ≃. γ) {a : α} {b : β} (h : f a = some b) :
    f.trans g a = g b := by
  rw [trans_apply, h, Option.bind_some]

end PEquiv

namespace Equiv

variable {α β : Type*} {p : α → Prop} [DecidablePred p]

/-- An equivalence of a subtype `{a // p a}` with `β`, as a partial equivalence `α ≃. β`: it sends
`a` to `e ⟨a, h⟩` when `h : p a`, and leaves the points outside the subtype unmatched. -/
def toPEquivOfSubtype (e : {a // p a} ≃ β) : α ≃. β where
  toFun a := if h : p a then some (e ⟨a, h⟩) else none
  invFun b := some (e.symm b).val
  inv a b := by
    simp only [Option.some.injEq, Option.dite_none_right_eq_some]
    constructor
    · rintro rfl
      exact ⟨(e.symm b).property, by simp⟩
    · rintro ⟨h, rfl⟩
      simp

@[simp]
theorem toPEquivOfSubtype_apply (e : {a // p a} ≃ β) (a : α) :
    e.toPEquivOfSubtype a = if h : p a then some (e ⟨a, h⟩) else none :=
  (rfl)

@[simp]
theorem symm_toPEquivOfSubtype_apply (e : {a // p a} ≃ β) (b : β) :
    e.toPEquivOfSubtype.symm b = some (e.symm b).val :=
  (rfl)

/-- `e.toPEquivOfSubtype` sends `a` to `b` exactly when `a` lies in the subtype and `e` sends it
to `b`. -/
theorem toPEquivOfSubtype_eq_some_iff (e : {a // p a} ≃ β) {a : α} {b : β} :
    e.toPEquivOfSubtype a = some b ↔ ∃ h : p a, e ⟨a, h⟩ = b := by
  simp

/-- `e.toPEquivOfSubtype` leaves `a` unmatched exactly when `a` lies outside the subtype. -/
theorem toPEquivOfSubtype_eq_none_iff (e : {a // p a} ≃ β) {a : α} :
    e.toPEquivOfSubtype a = none ↔ ¬p a := by
  simp

end Equiv
