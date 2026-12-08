/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Prelax

/-!
# Pointwise extensionality for prelax functors

A prelax functor is determined by its actions on objects, arrows and 2-cells.
Heterogeneous equalities compare the dependent actions without manually inserting
endpoint transports. This is the common underlying data comparison for lax,
oplax and pseudo functors, and for strict 2-functors.
-/

public section

namespace CategoryTheory.PrelaxFunctor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Pointwise extensionality for prelax functors, allowing different displayed
object and arrow endpoints in the heterogeneous data equalities. -/
theorem hext {F G : PrelaxFunctor B C}
    (h_obj : ∀ a, F.obj a = G.obj a)
    (h_map : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (h_map₂ : ∀ {a b : B} {f g : a ⟶ b} (α : f ⟶ g), HEq (F.map₂ α) (G.map₂ α)) :
    F = G := by
  rcases F with ⟨⟨⟨Fo, Fm⟩, F₂⟩, _, _⟩
  rcases G with ⟨⟨⟨Go, Gm⟩, G₂⟩, _, _⟩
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

end CategoryTheory.PrelaxFunctor
