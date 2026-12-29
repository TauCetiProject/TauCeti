/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Path

/-!
# Monotone maps and the positive local orientations of `ℝ`

A strictly increasing continuous map `g : ℝ → ℝ` carries the positive local orientation of `ℝ` at
`x` to the one at `g x` (`TauCeti.localHomologyMap_realLocalOrientation_of_strictMono`), and a
strictly decreasing one carries it to its negative
(`TauCeti.localHomologyMap_realLocalOrientation_of_strictAnti`). The positive local orientation at
`x` is the class of every path crossing `x` from left to right
(`TauCeti.coe_realLocalOrientation_eq_pathPairHom`), and `g` carries such a path to one crossing
`g x` from left to right, or from right to left when `g` decreases.

## Main results

* `TauCeti.localHomologyMap_realLocalOrientation_of_strictMono`: increasing maps preserve the
  positive local orientations.
* `TauCeti.localHomologyMap_realLocalOrientation_of_strictAnti`: decreasing maps reverse them.
-/

public section

noncomputable section

open CategoryTheory Set unitInterval

namespace TauCeti

variable {g : C(ℝ, ℝ)} {x y : ℝ}

/-- **Increasing maps preserve the positive local orientation of `ℝ`.** -/
theorem localHomologyMap_realLocalOrientation_of_strictMono (hg : StrictMono g) (hxy : g x = y)
    (h : g ⁻¹' {y} ⊆ {x}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g h 1 (realLocalOrientation x).val =
      (realLocalOrientation y).val := by
  subst hxy
  -- The image of a path crossing `x` from left to right crosses `g x` from left to right.
  let γ : C(I, ℝ) := ⟨fun t ↦ x - 1 + 2 * t, by fun_prop⟩
  have h₀ : γ 0 < x := by simp [γ]
  have h₁ : x < γ 1 := by simp only [γ, ContinuousMap.coe_mk, Icc.coe_one]; linarith
  have hrep := (isLocalCubicalRepresentative_ofCube_pathPairHom (S := {x}) γ h₀.ne h₁.ne').map g h
  rw [NormalizedCubicalChain.map_ofCube] at hrep
  rw [coe_realLocalOrientation_eq_pathPairHom γ h₀ h₁,
    coe_realLocalOrientation_eq_pathPairHom (g.comp γ) (hg h₀) (hg h₁)]
  exact hrep.unique (isLocalCubicalRepresentative_ofCube_pathPairHom (S := {g x}) (g.comp γ)
    (hg h₀).ne (hg h₁).ne')

/-- **Decreasing maps reverse the positive local orientation of `ℝ`.** -/
theorem localHomologyMap_realLocalOrientation_of_strictAnti (hg : StrictAnti g) (hxy : g x = y)
    (h : g ⁻¹' {y} ⊆ {x}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g h 1 (realLocalOrientation x).val =
      -(realLocalOrientation y).val := by
  subst hxy
  -- The image of a path crossing `x` from left to right crosses `g x` from right to left.
  let γ : C(I, ℝ) := ⟨fun t ↦ x - 1 + 2 * t, by fun_prop⟩
  have h₀ : γ 0 < x := by simp [γ]
  have h₁ : x < γ 1 := by simp only [γ, ContinuousMap.coe_mk, Icc.coe_one]; linarith
  have hrep := (isLocalCubicalRepresentative_ofCube_pathPairHom (S := {x}) γ h₀.ne h₁.ne').map g h
  rw [NormalizedCubicalChain.map_ofCube] at hrep
  rw [coe_realLocalOrientation_eq_pathPairHom γ h₀ h₁, ← LocalOrientation.coe_neg]
  exact hrep.unique (isLocalCubicalRepresentative_ofCube_neg_realLocalOrientation (g.comp γ)
    (hg h₀) (hg h₁))

end TauCeti
