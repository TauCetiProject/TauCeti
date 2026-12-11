/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Basic

/-!
# Basic lemmas for functors

This module provides `CategoryTheory.Functor.comp_square` for horizontally composing strictly
commuting squares of functors.
-/

public section

namespace CategoryTheory.Functor

/-- Horizontally compose two strictly commuting squares of functors. -/
lemma comp_square {𝒮 𝒯 𝒰 𝒳 𝒴 𝒵 : Type*}
    [Category* 𝒮] [Category* 𝒯] [Category* 𝒰]
    [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
    {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {r : 𝒵 ⥤ 𝒰}
    {F₁ : 𝒳 ⥤ 𝒴} {F₂ : 𝒴 ⥤ 𝒵} {f₁ : 𝒮 ⥤ 𝒯} {f₂ : 𝒯 ⥤ 𝒰}
    (w₁ : F₁ ⋙ q = p ⋙ f₁) (w₂ : F₂ ⋙ r = q ⋙ f₂) :
    (F₁ ⋙ F₂) ⋙ r = p ⋙ (f₁ ⋙ f₂) := by
  calc (F₁ ⋙ F₂) ⋙ r
    _ = F₁ ⋙ (F₂ ⋙ r) := rfl
    _ = F₁ ⋙ (q ⋙ f₂) := congrArg (F₁ ⋙ ·) w₂
    _ = (F₁ ⋙ q) ⋙ f₂ := rfl
    _ = (p ⋙ f₁) ⋙ f₂ := congrArg (· ⋙ f₂) w₁
    _ = p ⋙ (f₁ ⋙ f₂) := rfl

end CategoryTheory.Functor
