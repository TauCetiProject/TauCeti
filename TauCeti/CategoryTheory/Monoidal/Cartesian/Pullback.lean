/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pullbacks of product projections

In a cartesian monoidal category the first projection `G ⊗ H ⟶ G` is stable under base change:
its pullback along a morphism `f : X ⟶ G` is the first projection `X ⊗ H ⟶ X`, with `f ▷ H` as
the comparison map (`TauCeti.isPullback_fst_whiskerRight`). Symmetrically the second projection
`H ⊗ G ⟶ G` pulls back to `H ⊗ X ⟶ X`, with `H ◁ f` as the comparison map
(`TauCeti.isPullback_snd_whiskerLeft`). In particular these pullbacks exist
without assuming that the category has pullbacks.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The first projection `G ⊗ H ⟶ G` pulls back along `f : X ⟶ G` to the first projection
`X ⊗ H ⟶ X`: a point of `X` and a point of `G ⊗ H` over the same point of `G` are a point of
`X ⊗ H`. -/
theorem isPullback_fst_whiskerRight {X G : C} (f : X ⟶ G) (H : C) :
    IsPullback (fst X H) (f ▷ H) f (fst G H) :=
  IsPullback.of_isLimit' ⟨by simp⟩ <|
    PullbackCone.IsLimit.mk _ (fun c ↦ lift c.fst (c.snd ≫ snd G H)) (fun c ↦ by simp)
      (fun c ↦ by ext <;> simp [← c.condition]) (fun c m h₁ h₂ ↦ by ext <;> simp [← h₁, ← h₂])

/-- The second projection `H ⊗ G ⟶ G` pulls back along `f : X ⟶ G` to the second projection
`H ⊗ X ⟶ X`. -/
theorem isPullback_snd_whiskerLeft {X G : C} (f : X ⟶ G) (H : C) :
    IsPullback (snd H X) (H ◁ f) f (snd H G) :=
  IsPullback.of_isLimit' ⟨by simp⟩ <|
    PullbackCone.IsLimit.mk _ (fun c ↦ lift (c.snd ≫ fst H G) c.fst) (fun c ↦ by simp)
      (fun c ↦ by ext <;> simp [← c.condition]) (fun c m h₁ h₂ ↦ by ext <;> simp [← h₁, ← h₂])

end TauCeti
