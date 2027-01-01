/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Basic

/-!
# Basic facts about functions

Two distinct dependent functions witness that their domain is nonempty (`Function.nonempty_of_ne`).
Two dependent functions are equal if they agree at two given points and at every other point
(`Function.funext_of_ne_of_ne`).
A function that is a retract of a bijection is bijective (`Function.bijective_of_retract`). A map
into a subtype whose values are those of an injective map is injective
(`Function.Injective.of_val_eq`). Unique existence of a dependent function into subtypes is unique
existence of a dependent function whose values satisfy the predicates
(`Function.existsUnique_pi_subtype_iff`). Unique existence of a point with a property that only
points in the range of an injective map have can be tested on the source of the map
(`Function.Injective.existsUnique_iff_of_forall_mem_range`). A coordinatewise map `Pi.map f` between
products of nonempty types is surjective, or bijective, exactly when every `f i` is
(`Pi.map_surjective`, `Pi.map_bijective`), complementing Mathlib's `Pi.map_injective`.

If the range of `b` lies in the range of `a`, then `b` factors through `a` as
`a ∘ (invFun a ∘ b) = b` (`Function.comp_invFun_comp_of_range_subset`). If moreover `a` is
injective and `range b = range a ∩ W`, then `invFun a ∘ b` has range `a⁻¹(W)`
(`Function.Injective.range_invFun_comp`). If a class of predicates admits a universal predicate,
the diagonal complement lies outside the class (`Function.not_of_universal`).
-/

public section

namespace Function

/-- Two distinct dependent functions witness that their domain is nonempty. -/
theorem nonempty_of_ne {α : Sort*} {β : α → Sort*} {f₁ f₂ : ∀ a, β a} (h : f₁ ≠ f₂) :
    Nonempty α :=
  Classical.byContradiction fun hn ↦ h (funext fun a ↦ (hn ⟨a⟩).elim)

/-- Two dependent functions are equal if they agree at `a`, at `b`, and at every other point. -/
theorem funext_of_ne_of_ne {α : Sort*} {β : α → Sort*} {f g : ∀ x, β x} (a b : α)
    (ha : f a = g a) (hb : f b = g b) (h : ∀ x, x ≠ a → x ≠ b → f x = g x) : f = g := by
  funext x
  by_cases hxa : x = a
  · exact hxa ▸ ha
  by_cases hxb : x = b
  · exact hxb ▸ hb
  exact h x hxa hxb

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

/-- There is a unique dependent function into the subtypes `{x // p i x}` satisfying `P` if and only
if there is a unique dependent function satisfying `P` whose value at each `i` satisfies `p i`. -/
theorem existsUnique_pi_subtype_iff {ι : Sort*} {α : ι → Sort*} {p : ∀ i, α i → Prop}
    {P : (∀ i, α i) → Prop} :
    (∃! f : ∀ i, {x // p i x}, P fun i ↦ f i) ↔ ∃! g : ∀ i, α i, P g ∧ ∀ i, p i (g i) := by
  constructor
  · rintro ⟨f, hf, huniq⟩
    refine ⟨fun i ↦ f i, ⟨hf, fun i ↦ (f i).property⟩, fun g ⟨hg, hp⟩ ↦ ?_⟩
    rw [← huniq (fun i ↦ ⟨g i, hp i⟩) hg]
  · rintro ⟨g, ⟨hg, hp⟩, huniq⟩
    exact ⟨fun i ↦ ⟨g i, hp i⟩, hg, fun f hf ↦ funext fun i ↦ Subtype.ext <|
      congrFun (huniq (fun i ↦ f i) ⟨hf, fun i ↦ (f i).property⟩) i⟩

/-- If only points in the range of an injective map `f` satisfy `p`, then a unique point satisfies
`p` if and only if a unique point of the source satisfies `p ∘ f`. For a bijective map this is
`Function.Bijective.existsUnique_iff`. -/
theorem Injective.existsUnique_iff_of_forall_mem_range {α : Sort*} {β : Type*} {f : α → β}
    (hf : Injective f) {p : β → Prop} (hp : ∀ b, p b → b ∈ Set.range f) :
    (∃! b, p b) ↔ ∃! a, p (f a) := by
  refine ⟨fun ⟨b, hb, h⟩ ↦ ?_, fun ⟨a, ha, h⟩ ↦ ⟨f a, ha, fun b hb ↦ ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hp b hb
    exact ⟨a, hb, fun c hc ↦ hf (h _ hc)⟩
  · obtain ⟨c, rfl⟩ := hp b hb
    exact congrArg f (h c hb)

section invFun

open Set

variable {A B C : Type*} [Nonempty A] {a : A → C} {b : B → C}

/-- If the range of `b` lies in the range of `a`, then `b` factors through `a` as
`a ∘ (invFun a ∘ b) = b`. -/
theorem comp_invFun_comp_of_range_subset (h : range b ⊆ range a) : a ∘ (invFun a ∘ b) = b :=
  funext fun y ↦ invFun_eq (h (mem_range_self y))

/-- If `a` is injective and `range b = range a ∩ W`, then `invFun a ∘ b` has range `a⁻¹(W)`. -/
theorem Injective.range_invFun_comp (ha : Injective a) {W : Set C} (h : range b = range a ∩ W) :
    range (invFun a ∘ b) = a ⁻¹' W := by
  have hab := comp_invFun_comp_of_range_subset (h.trans_le inter_subset_left)
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    exact ((congrFun hab y).symm ▸ h.le (mem_range_self y)).2
  · obtain ⟨y, hy⟩ := h.ge ⟨mem_range_self x, hx⟩
    exact ⟨y, by rw [comp_apply, hy, leftInverse_invFun ha]⟩

end invFun

/-- **Diagonalization against a universal predicate.** If every predicate in a class `C` is
extensionally equal to a section `U e` of `U : α → α → Prop`, then the diagonal complement
`fun a => ¬ U a a` does not belong to `C`. -/
theorem not_of_universal {α : Sort*} {U : α → α → Prop} {C : (α → Prop) → Prop}
    (hU : ∀ p : α → Prop, C p → ∃ e : α, ∀ a, p a ↔ U e a) :
    ¬ C fun a => ¬ U a a := fun h => by
  obtain ⟨e, he⟩ := hU _ h
  exact iff_not_self (he e).symm

end Function

namespace Pi

variable {ι : Sort*} {α β : ι → Sort*} {f : ∀ i, α i → β i}

/-- A coordinatewise map onto a product of nonempty types is surjective exactly when every
coordinate map is. -/
@[simp]
theorem map_surjective [∀ i, Nonempty (β i)] :
    Function.Surjective (Pi.map f) ↔ ∀ i, Function.Surjective (f i) where
  mp h i y := by
    classical
    obtain ⟨x, hx⟩ := h (Function.update (fun i ↦ Classical.choice inferInstance) i y)
    exact ⟨x i, by simpa using congrFun hx i⟩
  mpr := .piMap

/-- A coordinatewise map between products of nonempty types is bijective exactly when every
coordinate map is. -/
@[simp]
theorem map_bijective [∀ i, Nonempty (α i)] :
    Function.Bijective (Pi.map f) ↔ ∀ i, Function.Bijective (f i) := by
  have (i : ι) : Nonempty (β i) := (‹∀ i, Nonempty (α i)› i).map (f i)
  simp only [Function.Bijective, Pi.map_injective, map_surjective, forall_and]

end Pi
