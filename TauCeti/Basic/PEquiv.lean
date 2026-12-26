/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.PEquiv
public import Mathlib.Basic.Opposite

/-!
# Partial equivalences: composition, opposite types, subtypes and relations

The composite `f.trans g` of partial equivalences sends `a` to `(f a).bind g`: to `none` when `f`
leaves `a` unmatched, and to `g b` when `f a = some b`.

A partial equivalence `f : α ≃. β` induces the partial equivalence `f.op : αᵒᵖ ≃. βᵒᵖ`, which acts
as `f` on the underlying elements. It is the partial bijection of vertices carried by the opposite
of a quiver with a partial translation: there arrows are reversed, and the vertices are relabelled
along `Opposite.op`.

An equivalence `e : {a // p a} ≃ β` is the partial equivalence `e.toPEquivOfSubtype : α ≃. β`
defined exactly on the points satisfying `p`; every point of `β` is matched.

A relation `r : α → β → Prop` relating each point of either side to at most one point of the other
is the partial equivalence `PEquiv.ofRel r`, which sends `a` to `b` exactly when `r a b`.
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

section OfRel

variable {r : α → β → Prop}

open scoped Classical in
/-- The partial function sending `a` to some `b` with `r a b`, if there is one. When each `a` is
related to at most one `b`, its value at `a` is exactly the `b` related to `a`. -/
private noncomputable def ofRelFun (r : α → β → Prop) (a : α) : Option β :=
  if h : ∃ b, r a b then some h.choose else none

private theorem ofRelFun_eq_some_iff (hr : ∀ a b b', r a b → r a b' → b = b') {a : α} {b : β} :
    ofRelFun r a = some b ↔ r a b := by
  unfold ofRelFun
  split_ifs with h
  · exact ⟨fun hb ↦ Option.some.inj hb ▸ h.choose_spec,
      fun hab ↦ congrArg some (hr a _ _ h.choose_spec hab)⟩
  · exact ⟨fun hb ↦ by simp at hb, fun hab ↦ (h ⟨b, hab⟩).elim⟩

/-- A relation `r` relating each `a` to at most one `b` and each `b` to at most one `a`, as a
partial equivalence: it sends `a` to the `b` with `r a b`, and leaves `a` unmatched if there is
none. -/
noncomputable def ofRel (r : α → β → Prop) (hl : ∀ a b b', r a b → r a b' → b = b')
    (hr : ∀ a a' b, r a b → r a' b → a = a') : α ≃. β where
  toFun := ofRelFun r
  invFun := ofRelFun (flip r)
  inv _ _ :=
    (ofRelFun_eq_some_iff (r := flip r) fun b a a' hab hab' ↦ hr a a' b hab hab').trans
      (ofRelFun_eq_some_iff hl).symm

/-- `PEquiv.ofRel r hl hr` sends `a` to `b` exactly when `r a b`. -/
@[simp]
theorem ofRel_eq_some_iff {hl : ∀ a b b', r a b → r a b' → b = b'}
    {hr : ∀ a a' b, r a b → r a' b → a = a'} {a : α} {b : β} :
    ofRel r hl hr a = some b ↔ r a b := by
  rw [ofRel, coe_mk_apply, ofRelFun_eq_some_iff hl]

/-- `PEquiv.ofRel r hl hr` leaves `a` unmatched exactly when `a` is related to nothing. -/
theorem ofRel_eq_none_iff {hl : ∀ a b b', r a b → r a b' → b = b'}
    {hr : ∀ a a' b, r a b → r a' b → a = a'} {a : α} :
    ofRel r hl hr a = none ↔ ∀ b, ¬r a b := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, ofRel_eq_some_iff]

/-- The inverse of `PEquiv.ofRel r hl hr` is `PEquiv.ofRel` of the converse relation. -/
@[simp]
theorem symm_ofRel {hl : ∀ a b b', r a b → r a b' → b = b'}
    {hr : ∀ a a' b, r a b → r a' b → a = a'} :
    (ofRel r hl hr).symm =
      ofRel (flip r) (fun b a a' hab hab' ↦ hr a a' b hab hab')
        (fun b b' a hab hab' ↦ hl a b b' hab hab') :=
  (rfl)

end OfRel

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
