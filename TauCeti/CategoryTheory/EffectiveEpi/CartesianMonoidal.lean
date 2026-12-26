/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import TauCeti.CategoryTheory.EffectiveEpi.Retract

/-!
# Effective epimorphisms and products

In a cartesian monoidal category a morphism `p : G ⟶ Q` is a retract of its square `p ⊗ₘ p`,
through the diagonals of `G` and `Q` and the first projections. So `p` is an effective epimorphism
when `p ⊗ₘ p` is one (`TauCeti.effectiveEpi_of_effectiveEpi_tensorHom`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G Q : C}

/-- A morphism whose tensor square is an effective epimorphism is an effective epimorphism. -/
theorem effectiveEpi_of_effectiveEpi_tensorHom (p : G ⟶ Q) [EffectiveEpi (p ⊗ₘ p)] :
    EffectiveEpi p :=
  -- `p` is a retract of `p ⊗ₘ p`, through the diagonals and the first projections
  RetractArrow.effectiveEpi (g := p ⊗ₘ p)
    { i := Arrow.homMk (lift (𝟙 G) (𝟙 G)) (lift (𝟙 Q) (𝟙 Q))
        (by apply CartesianMonoidalCategory.hom_ext <;> simp)
      r := Arrow.homMk (fst G G) (fst Q Q) (by simp)
      retract := by ext <;> simp }

end TauCeti
