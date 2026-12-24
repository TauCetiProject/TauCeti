/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# The cylinder on a point

The cylinder `Δ[0] ⊗ Δ[1]` is the interval `Δ[1]`, through the path
`Δ[1] ⟶ Δ[0] ⊗ Δ[1]` whose second component is the identity. This file identifies the ends of this
path with the ends `ι₀` and `ι₁` of the cylinder.

## Main results

* `SSet.δ_one_comp_lift_from_id`, `SSet.δ_zero_comp_lift_from_id`: the initial and the final end of
  the path `Δ[1] ⟶ Δ[0] ⊗ Δ[1]`.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

/-- The initial end of the path `Δ[1] ⟶ Δ[0] ⊗ Δ[1]`. -/
lemma δ_one_comp_lift_from_id :
    stdSimplex.{u}.δ 1 ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) = (ι₀ : Δ[0] ⟶ _) := by
  rw [comp_lift, Category.comp_id, stdSimplex.δ_one_eq_const, lift_const_zero_eq_comp_ι₀,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]

/-- The final end of the path `Δ[1] ⟶ Δ[0] ⊗ Δ[1]`. -/
lemma δ_zero_comp_lift_from_id :
    stdSimplex.{u}.δ 0 ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) = (ι₁ : Δ[0] ⟶ _) := by
  rw [comp_lift, Category.comp_id, stdSimplex.δ_zero_eq_const, lift_const_one_eq_comp_ι₁,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]

end SSet
