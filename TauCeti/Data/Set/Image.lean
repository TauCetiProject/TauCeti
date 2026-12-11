/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Image

/-!
# Images of sets under compositions

This file contains elementary lemmas about images of sets under composed functions, about
preimages under an injective function of the range of a composition or of a single value, and
about the smallest set stable under an involution containing a given set.
-/

public section

open Function Set

namespace TauCeti

/-- If `c` maps `A` onto `S` with the point `ζ ∈ S` deleted, then restoring the value `g ζ` to the
image of `A` under `g ∘ c` recovers the image of `S` under `g`. -/
lemma insert_image_comp_of_image_eq_sdiff_singleton {α β γ : Type*} {c : α → β}
    {g : β → γ} {A : Set α} {S : Set β} {ζ : β} (hc : c '' A = S \ {ζ}) (hζ : ζ ∈ S) :
    insert (g ζ) ((g ∘ c) '' A) = g '' S := by
  rw [image_comp, hc, ← image_insert_eq, insert_sdiff_self_of_mem hζ]

/-- If `g'` and `g` are intertwined by `ι` along `f` on `s ∩ A`, `f` maps `s ∩ A` into `B`, and for
`z ∈ s` with `f z ∈ B` the point `g' (f z)` lies in `U` exactly when `z ∈ A`, then the image of
`g '' (s ∩ A)` under `ι` is the part in `U` of the image under `g'` of `f '' s ∩ B`. -/
lemma image_image_inter_eq_inter_image {α β γ δ : Type*} {A s : Set α} {B : Set β} {U : Set δ}
    {f : α → β} {g : α → γ} {g' : β → δ} {ι : γ → δ} (hform : ∀ z ∈ s ∩ A, g' (f z) = ι (g z))
    (hAB : MapsTo f (s ∩ A) B) (hU : ∀ z ∈ s, f z ∈ B → (g' (f z) ∈ U ↔ z ∈ A)) :
    ι '' (g '' (s ∩ A)) = U ∩ g' '' (f '' s ∩ B) := by
  grind [MapsTo]

end TauCeti

namespace Function.Injective

variable {α β γ : Type*} {f : β → γ}

/-- An injective function `f` pulls the range of `f ∘ g` back to the range of `g`. -/
theorem preimage_range_comp (hf : Injective f) (g : α → β) : f ⁻¹' range (f ∘ g) = range g := by
  rw [range_comp, hf.preimage_image]

/-- The fibre of an injective function `f` over `f a` is `{a}`. -/
theorem preimage_singleton (hf : Injective f) (a : β) : f ⁻¹' {f a} = {a} := by
  rw [← image_singleton, hf.preimage_image]

end Function.Injective

namespace Function.Involutive

variable {α : Type*} {f : α → α}

/-- For an involution `f`, the union of a set `s` with its preimage under `f` is stable under `f`:
it is the smallest such set containing `s`. -/
theorem preimage_union_preimage (hf : Involutive f) (s : Set α) :
    f ⁻¹' (s ∪ f ⁻¹' s) = s ∪ f ⁻¹' s := by
  rw [preimage_union, hf.preimage s, union_comm]

/-- For an involution `f`, if `t` is disjoint from `s ∪ f ⁻¹' s`, then `s` is disjoint from
`t ∪ f ⁻¹' t`. -/
theorem disjoint_union_preimage (hf : Involutive f) {s t : Set α}
    (h : Disjoint (s ∪ f ⁻¹' s) t) : Disjoint s (t ∪ f ⁻¹' t) :=
  disjoint_union_right.2 ⟨disjoint_of_subset_left subset_union_left h,
    disjoint_left.2 fun x hx hfx ↦ disjoint_left.1 h (Or.inr (by rwa [mem_preimage, hf x])) hfx⟩

/-- For an involution `f`, the union of `{a}` with its preimage under `f` is `{a, f a}`. -/
theorem singleton_union_preimage (hf : Involutive f) (a : α) :
    ({a} ∪ f ⁻¹' {a} : Set α) = {a, f a} := by
  ext x
  simp only [mem_union, mem_singleton_iff, mem_preimage, mem_insert_iff]
  constructor
  · rintro (rfl | hx)
    · exact Or.inl rfl
    · exact Or.inr (by rw [← hx, hf x])
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (hf a)

/-- For an involution `f`, if `a ∉ s ∪ f ⁻¹' s`, then `{a, f a} ⊆ (s ∪ f ⁻¹' s)ᶜ`. -/
theorem pair_subset_compl_union_preimage (hf : Involutive f) {s : Set α} {a : α}
    (ha : a ∉ s ∪ f ⁻¹' s) : ({a, f a} : Set α) ⊆ (s ∪ f ⁻¹' s)ᶜ :=
  insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr fun h ↦
    ha (by rwa [← mem_preimage, hf.preimage_union_preimage s] at h)⟩

end Function.Involutive
