/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Option.Basic

/-!
# Basic lemmas on `Option`

* `Option.unattach_bind`: forgetting subtype membership commutes with `Option.bind`.
* `Option.unattach_inj`, `Option.unattach_map`, `Option.map_unattach_eq_map_val`: injectivity of
  `Option.unattach` and compatibility with `Option.map`.
* `Option.elim_le`: a common upper bound of both branches bounds `Option.elim`.
* `Option.elim_eq_add`: with values in an `AddZeroClass`, `Option.elim` splits as the sum of its
  two branches, each with `0` in the other.
-/

public section

namespace Option

/-- Forgetting subtype membership commutes with `Option.bind`. -/
@[simp]
theorem unattach_bind {α β : Type*} {q : β → Prop} (o : Option α)
    (f : α → Option {y // q y}) :
    (o.bind f).unattach = o.bind fun x ↦ (f x).unattach := by
  cases o <;> simp

/-- `Option.unattach` is injective. -/
@[simp]
theorem unattach_inj {α : Type*} {p : α → Prop} {o₁ o₂ : Option {x // p x}} :
    o₁.unattach = o₂.unattach ↔ o₁ = o₂ := by
  cases o₁ <;> cases o₂ <;> simp [Subtype.ext_iff]

/-- Forgetting subtype membership after mapping into a subtype drops the proof component. -/
@[simp]
theorem unattach_map {α β : Type*} {q : β → Prop} (o : Option α)
    (g : α → β) (hg : ∀ x, q (g x)) :
    (o.map fun x ↦ (⟨g x, hg x⟩ : {y // q y})).unattach = o.map g := by
  cases o <;> rfl

/-- Mapping after `Option.unattach` composes with `Subtype.val`. -/
theorem map_unattach_eq_map_val {α β : Type*} {p : α → Prop} (o : Option {x // p x}) (g : α → β) :
    o.unattach.map g = o.map fun x ↦ g x.val := by
  cases o <;> rfl

/-- If `b` and every value of `f` lie below `c`, then so does `o.elim b f`. -/
theorem elim_le {α β : Type*} [LE β] {b c : β} {f : α → β} (hb : b ≤ c) (hf : ∀ a, f a ≤ c)
    (o : Option α) : o.elim b f ≤ c := by
  cases o
  exacts [hb, hf _]

/-- With values in an `AddZeroClass`, `o.elim a f` splits into its two branches:
`o.elim a f = o.elim a 0 + o.elim 0 f`. -/
theorem elim_eq_add {α M : Type*} [AddZeroClass M] (o : Option α) (a : M) (f : α → M) :
    o.elim a f = o.elim a (fun _ ↦ 0) + o.elim 0 f := by
  cases o <;> simp

end Option
