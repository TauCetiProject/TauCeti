/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Order.Hom.Set

/-!
# Comparing monotone quotients of a linear order

Two monotone surjections identifying the same pairs of points determine the same ordered
quotient up to unique order isomorphism. It suffices to compare pairs in increasing order.
-/

public section

open Function

/-- Monotone surjections with the same fibres differ by a unique order isomorphism. -/
theorem Monotone.existsUnique_orderIso_comp_eq {α β γ : Type*} [LinearOrder α] [PartialOrder β]
    [PartialOrder γ] {f : α → β} {g : α → γ} (hf : Monotone f) (hg : Monotone g)
    (sf : Surjective f) (sg : Surjective g)
    (h : ∀ x y, x < y → (f x = f y ↔ g x = g y)) :
    ∃! e : β ≃o γ, e ∘ f = g := by
  have hle (x y : α) : g x ≤ g y ↔ f x ≤ f y := by
    rcases le_or_gt x y with hxy | hyx
    · exact iff_of_true (hg hxy) (hf hxy)
    · rw [(hg hyx.le).ge_iff_eq, (hf hyx.le).ge_iff_eq, h y x hyx]
  obtain ⟨r, hr⟩ := sf.hasRightInverse
  have he : (g ∘ r) ∘ f = g := by
    funext x
    exact le_antisymm ((hle _ _).mpr (hr (f x)).le) ((hle _ _).mpr (hr (f x)).ge)
  have hm (x y : β) : (g ∘ r) x ≤ (g ∘ r) y ↔ x ≤ y := by
    rw [comp_apply, comp_apply, hle, hr x, hr y]
  have hs : Surjective (g ∘ r) := Surjective.of_comp (g := f) (he.symm ▸ sg)
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff _ hm) hs, he, ?_⟩
  intro e he'
  exact DFunLike.coe_injective (sf.injective_comp_right (he'.trans he.symm))
