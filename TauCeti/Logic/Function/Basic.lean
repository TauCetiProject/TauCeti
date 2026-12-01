/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Unique
public import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Equiv.Defs

/-!
# Basic facts about functions

Two distinct dependent functions witness that their domain is nonempty (`Function.nonempty_of_ne`).
A function that is a retract of a bijection is bijective (`Function.bijective_of_retract`). A map
into a subtype whose values are those of an injective map is injective
(`Function.Injective.of_val_eq`). Over a unique index type, evaluating a family at `default` is
injective if and only if the family is (`Function.injective_apply_default_iff`).
-/

public section

namespace Function

/-- Two distinct dependent functions witness that their domain is nonempty. -/
theorem nonempty_of_ne {α : Sort*} {β : α → Sort*} {f₁ f₂ : ∀ a, β a} (h : f₁ ≠ f₂) :
    Nonempty α :=
  Classical.byContradiction fun hn ↦ h (funext fun a ↦ (hn ⟨a⟩).elim)

/-- A map `Φ` that is a retract of a bijection `Φ'` is bijective: if `a`, `b` embed the source
and target of `Φ` into those of `Φ'` with retractions `c`, `d`, `Φ'` restricts to `Φ` along them
in both directions. -/
theorem bijective_of_retract {A B A' B' : Type*} {Φ : A → B} {Φ' : A' → B'} {a : A → A'}
    {c : A' → A} {b : B → B'} {d : B' → B} (hΦ' : Bijective Φ')
    (ha : ∀ z, Φ' (a z) = b (Φ z)) (hb : ∀ z, Φ (c z) = d (Φ' z)) (hc : LeftInverse c a)
    (hd : LeftInverse d b) : Bijective Φ :=
  ⟨fun z z' h ↦ by rw [← hc z, ← hc z', hΦ'.1 ((ha z).trans (h ▸ (ha z').symm))],
    fun g ↦ by
      obtain ⟨z, hz⟩ := hΦ'.2 (b g)
      exact ⟨c z, by rw [hb, hz, hd]⟩⟩

/-- A map `g` into a subtype is injective when its values are those of an injective map `f`. -/
theorem Injective.of_val_eq {α β : Sort*} {p : β → Prop} {f : α → β} {g : α → Subtype p}
    (hf : Injective f) (h : ∀ a, (g a : β) = f a) : Injective g :=
  fun a b hab => hf (by rw [← h, ← h, hab])

/-- For a unique index type `σ`, the slice `i ↦ P i default` of a family `P : ι → σ → α` is
injective if and only if `P` is injective. -/
theorem injective_apply_default_iff {ι σ α : Sort*} [Unique σ] (P : ι → σ → α) :
    Injective (fun i ↦ P i default) ↔ Injective P :=
  Equiv.comp_injective P (Equiv.funUnique σ α)

end Function
