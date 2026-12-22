/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback

/-!
# Constructors for chosen pullbacks

Package a pullback square as a chosen pullback, and construct a chosen triple pullback
from its outer projections and its comparison to the pullback of the first and third maps.
-/

public section

namespace CategoryTheory

open Limits

universe u v

variable {C : Type u} [Category.{v} C]

/-- The chosen pullback supplied by a pullback square, with structure map `p ≫ x`. -/
@[expose, simps pullback p₁ p₂ p]
noncomputable def IsPullback.chosenPullback {A B O P : C} {x : A ⟶ O} {y : B ⟶ O}
    {p : P ⟶ A} {q : P ⟶ B} (h : IsPullback p q x y) : ChosenPullback x y where
  pullback := P
  p₁ := p
  p₂ := q
  condition := h.w
  isLimit := h.isLimit
  hp₁ := rfl

/-- A chosen triple pullback from explicit outer projections and a comparison map that
commutes with those projections. The compatibility over the base follows from the first
projection equation. -/
@[expose, simps chosenPullback p₁ p₃ l_f]
def Limits.ChosenPullback₃.ofProjections {A B D O : C}
    {fA : A ⟶ O} {fB : B ⟶ O} {fD : D ⟶ O}
    {s₁₂ : ChosenPullback fA fB} {s₂₃ : ChosenPullback fB fD} {s₁₃ : ChosenPullback fA fD}
    (c : ChosenPullback s₁₂.p₂ s₂₃.p₁) (p₁ : c.pullback ⟶ A) (p₃ : c.pullback ⟶ D)
    (hp₁ : c.p₁ ≫ s₁₂.p₁ = p₁) (hp₃ : c.p₂ ≫ s₂₃.p₂ = p₃)
    (l : c.pullback ⟶ s₁₃.pullback) (hl : l ≫ s₁₃.p₁ = p₁) (hr : l ≫ s₁₃.p₂ = p₃) :
    ChosenPullback₃ s₁₂ s₂₃ s₁₃ where
  chosenPullback := c
  p₁ := p₁
  p₃ := p₃
  hp₁ := hp₁
  hp₃ := hp₃
  l := ⟨l, hl, hr, by rw [← s₁₃.hp₁, ← s₁₂.hp₁, reassoc_of% hl, reassoc_of% hp₁]⟩

end CategoryTheory
