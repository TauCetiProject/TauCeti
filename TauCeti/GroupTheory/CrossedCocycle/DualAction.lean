/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.End
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Crossed cocycles with values in characters

An action `β` of `Γ` by automorphisms of `M` gives the dual action `MonoidHom.dualAction` of `Γ` on
the characters `M →* A`. This file restricts a crossed cocycle with values in the characters of `M`
along compatible homomorphisms `Δ →* Γ` and `N →* M`.

The crossed cocycles with values in `M →* A` are themselves the characters of a commutative group,
see `TauCeti.CrossedCocycle.CharacterGroup`.

## Main definitions

* `TauCeti.CrossedCocycle.compDual`: restriction of a cocycle of characters.

## Main results

* `TauCeti.CrossedCocycle.compDual_smul`: restriction commutes with gauge.
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ Δ M N A : Type*} [Monoid Γ] [Monoid Δ] [MulOneClass M] [MulOneClass N] [CommGroup A]
  {β : Γ →* MulAut M} {β' : Δ →* MulAut N} (c : CrossedCocycle (β.dualAction A)) (g : Δ →* Γ)
  (f : N →* M) (hf : ∀ δ n, f (β' δ n) = β (g δ) (f n))

/-- **Restriction of a cocycle of characters.** Let `Δ` act on `N`, and let `g : Δ → Γ` and
`f : N → M` be compatible homomorphisms. A cocycle `c` of characters of `M` restricts to the
cocycle `δ ↦ c (g δ) ∘ f` of characters of `N`. -/
def compDual : CrossedCocycle (β'.dualAction A) :=
  (c.comap g).map (MonoidHom.compHom' f) fun δ θ ↦ by
    ext n
    obtain ⟨n, rfl⟩ := (β' δ).surjective n
    simp [hf]

@[simp]
theorem compDual_apply (δ : Δ) : c.compDual g f hf δ = (c (g δ)).comp f := by
  ext n
  simp [compDual]

@[simp]
theorem compDual_one : (1 : CrossedCocycle (β.dualAction A)).compDual g f hf = 1 := by
  simp [compDual]

/-- Restriction commutes with gauge. -/
@[simp]
theorem compDual_smul (a : M →* A) : (a • c).compDual g f hf = a.comp f • c.compDual g f hf := by
  ext δ n
  obtain ⟨n, rfl⟩ := (β' δ).surjective n
  simp [hf]

end TauCeti.CrossedCocycle
