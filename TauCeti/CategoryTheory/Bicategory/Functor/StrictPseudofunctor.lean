/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Extensionality for strict 2-functors

A strict pseudofunctor is determined by its actions on objects, arrows and 2-cells:
its comparison isomorphisms are forced by strictness. This lets strict inverse laws
be proved from the underlying maps, without comparing redundant coherence data.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Strict 2-functors with the same underlying prelax functor are equal. -/
@[ext]
theorem ext {F G : StrictPseudofunctor B C}
    (h : F.toPrelaxFunctor = G.toPrelaxFunctor) : F = G := by
  rcases F with ⟨⟨⟨F, Fi, Fc, _⟩, _, hFi⟩, _, hFc⟩
  rcases G with ⟨⟨⟨G, Gi, Gc, _⟩, _, hGi⟩, _, hGc⟩
  cases h
  have hi : Fi = Gi := by
    funext a
    exact (hFi a).trans (hGi a).symm
  have hc : @Fc = @Gc := by
    funext a b c f g
    exact (hFc f g).trans (hGc f g).symm
  cases hi
  cases hc
  rfl

/-- Pointwise extensionality for strict 2-functors. Heterogeneous equalities allow the
object and arrow maps to be compared without manually transporting 2-cells. -/
theorem hext {F G : StrictPseudofunctor B C}
    (h_obj : ∀ a, F.obj a = G.obj a)
    (h_map : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (h_map₂ : ∀ {a b : B} {f g : a ⟶ b} (α : f ⟶ g), HEq (F.map₂ α) (G.map₂ α)) :
    F = G := by
  apply ext
  rcases F with ⟨⟨⟨⟨⟨⟨Fo, Fm⟩, F₂⟩, _, _⟩, _, _, _⟩, _, _⟩, _, _⟩
  rcases G with ⟨⟨⟨⟨⟨⟨Go, Gm⟩, G₂⟩, _, _⟩, _, _, _⟩, _, _⟩, _, _⟩
  obtain rfl : Fo = Go := funext h_obj
  have hm : @Fm = @Gm := by
    funext a b f
    exact eq_of_heq (h_map f)
  cases hm
  have h₂ : @F₂ = @G₂ := by
    funext a b f g α
    exact eq_of_heq (h_map₂ α)
  cases h₂
  rfl

end CategoryTheory.StrictPseudofunctor
