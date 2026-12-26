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
Pullback squares for the pairs and for two of these pullbacks also give a chosen triple pullback.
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

section

variable {X₁ X₂ X₃ S Q₁₂ Q₂₃ Q₁₃ T : C} {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S} {f₃ : X₃ ⟶ S}
  {a₁₂ : Q₁₂ ⟶ X₁} {b₁₂ : Q₁₂ ⟶ X₂} {a₂₃ : Q₂₃ ⟶ X₂} {b₂₃ : Q₂₃ ⟶ X₃} {a₁₃ : Q₁₃ ⟶ X₁}
  {b₁₃ : Q₁₃ ⟶ X₃} (H₁₂ : IsPullback a₁₂ b₁₂ f₁ f₂) (H₂₃ : IsPullback a₂₃ b₂₃ f₂ f₃)
  (H₁₃ : IsPullback a₁₃ b₁₃ f₁ f₃) {d₁ : T ⟶ Q₁₂} {d₂ : T ⟶ Q₂₃} {d₀ : T ⟶ Q₁₃}
  (hT : IsPullback d₁ d₂ b₁₂ a₂₃) (h₁ : d₁ ≫ a₁₂ = d₀ ≫ a₁₃) (h₂ : d₂ ≫ b₂₃ = d₀ ≫ b₁₃)

/-- The threefold fibre product of `f₁`, `f₂` and `f₃` given by fibre products `Q₁₂`, `Q₂₃` and
`Q₁₃` of the pairs and a fibre product `T` of `Q₁₂` and `Q₂₃` over `X₂`. The points of `T` are
triples `(x, y, z)` of points of `X₁`, `X₂` and `X₃` over the same point of `S`; the maps `d₁`,
`d₂` and `d₀` send this triple to `(x, y)`, `(y, z)` and `(x, z)`. -/
@[expose, simps! chosenPullback p₁ p₃ l_f]
noncomputable def IsPullback.chosenPullback₃ :
    ChosenPullback₃ H₁₂.chosenPullback H₂₃.chosenPullback H₁₃.chosenPullback :=
  -- The middle projection is `d₂ ≫ a₂₃`, not the default `d₁ ≫ b₁₂`: the cocycle condition of
  -- `Pseudofunctor.DescentData.ofIsPullback` is stated with it.
  .ofProjections { hT.chosenPullback with p := d₂ ≫ a₂₃, hp₁ := hT.w } (d₀ ≫ a₁₃) (d₀ ≫ b₁₃)
    h₁ h₂ d₀ rfl rfl

/-- The projection to the pair `(1, 2)` is `d₁`. -/
@[simp]
lemma IsPullback.chosenPullback₃_p₁₂ :
    (H₁₂.chosenPullback₃ H₂₃ H₁₃ hT h₁ h₂).p₁₂ = d₁ :=
  (rfl)

/-- The projection to the pair `(2, 3)` is `d₂`. -/
@[simp]
lemma IsPullback.chosenPullback₃_p₂₃ :
    (H₁₂.chosenPullback₃ H₂₃ H₁₃ hT h₁ h₂).p₂₃ = d₂ :=
  (rfl)

/-- The projection to the pair `(1, 3)` is `d₀`. -/
@[simp]
lemma IsPullback.chosenPullback₃_p₁₃ :
    (H₁₂.chosenPullback₃ H₂₃ H₁₃ hT h₁ h₂).p₁₃ = d₀ :=
  (rfl)

/-- The projection to `X₂` is that of `Q₂₃` after `d₂`. -/
@[simp]
lemma IsPullback.chosenPullback₃_p₂ :
    (H₁₂.chosenPullback₃ H₂₃ H₁₃ hT h₁ h₂).p₂ = d₂ ≫ a₂₃ :=
  (rfl)

/-- The structure map to `S` is that of `Q₁₂` after `d₁`. -/
@[simp]
lemma IsPullback.chosenPullback₃_p :
    (H₁₂.chosenPullback₃ H₂₃ H₁₃ hT h₁ h₂).p = d₁ ≫ a₁₂ ≫ f₁ :=
  (rfl)

end

end CategoryTheory
