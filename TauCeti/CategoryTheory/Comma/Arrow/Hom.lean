/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Maps in the arrow category determined by one component

A map in the arrow category of `C` has a domain and a codomain component. This file collects the
situations in which one component suffices to determine it: maps into a monomorphism, such as an
identity, are determined by their codomain component, maps out of an epimorphism by their domain
component, and maps into the left side of a pullback square by their codomain component together
with their composite with the square. It also defines the canonical maps `Arrow.toMkId : f ⟶ 𝟙 B`
and `Arrow.ofMkId : 𝟙 A ⟶ f` of an arrow `f : A ⟶ B`.
-/

public section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The map underlying the arrow of a monomorphism is a monomorphism. -/
@[to_dual epi_mk_hom
/-- The map underlying the arrow of an epimorphism is an epimorphism. -/]
instance Arrow.mono_mk_hom {A B : C} (f : A ⟶ B) [Mono f] : Mono (Arrow.mk f).hom := ‹_›

/-- A map of arrows into a monomorphism is determined by its codomain component. -/
@[to_dual (reorder := f g) hom_ext_of_epi_hom
/-- A map of arrows out of an epimorphism is determined by its domain component. -/]
lemma Arrow.hom_ext_of_mono_hom {f g : Arrow C} [Mono g.hom] {φ ψ : f ⟶ g}
    (h : φ.right = ψ.right) : φ = ψ :=
  Arrow.hom_ext _ _ ((cancel_mono g.hom).1 (by rw [Arrow.w, Arrow.w, h])) h

/-- The map from an arrow `f : A ⟶ B` to the identity of its codomain, with components `f` and
`𝟙 B`. -/
@[to_dual ofMkId
/-- The map to an arrow `f : A ⟶ B` from the identity of its domain, with components `𝟙 A` and
`f`. -/]
def Arrow.toMkId (f : Arrow C) : f ⟶ Arrow.mk (𝟙 f.right) :=
  Arrow.homMk f.hom (𝟙 _) (by simp)

@[to_dual (attr := simp) ofMkId_right]
lemma Arrow.toMkId_left (f : Arrow C) : f.toMkId.left = f.hom := (rfl)

@[to_dual (attr := simp) ofMkId_left]
lemma Arrow.toMkId_right (f : Arrow C) : f.toMkId.right = 𝟙 f.right := (rfl)

/-- A map into the left side of a pullback square of arrows is determined by its codomain component
and its composite with the square. -/
lemma Arrow.hom_ext_of_isPullback {e f g : Arrow C} {φ : f ⟶ g}
    (hφ : IsPullback φ.left f.hom g.hom φ.right) {α β : e ⟶ f} (h : α ≫ φ = β ≫ φ)
    (hr : α.right = β.right) : α = β :=
  Arrow.hom_ext _ _ (hφ.hom_ext congr(($h).left) (by rw [Arrow.w, Arrow.w, hr])) hr

end CategoryTheory
