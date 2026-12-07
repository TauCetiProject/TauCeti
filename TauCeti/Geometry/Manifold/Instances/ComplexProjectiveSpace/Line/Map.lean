/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere

import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
import TauCeti.Geometry.Manifold.Projectivization.Map

/-!
# The line of an injective linear map

A line of `CPⁿ⁺¹`, parametrized by the Riemann sphere, is the map `[x] ↦ [A x]` of an injective
linear map `A : ℂ² → ℂⁿ⁺²`, read through the identifications `OnePoint.equivProjectivization` of the
Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of `CPⁿ⁺¹` with
`ℙ ℂ (Fin (n + 2) → ℂ)`. The results on lines elsewhere take such a map as a sphere `u` together
with the identity `∀ x, homeomorphProjectivization (n + 1) (u x) = Projectivization.map A hA x`,
as in `TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_iff`. This file
constructs the sphere of a given `A`, `TauCeti.ComplexProjectiveSpace.line A hA`, so that these
results can be applied to every injective `A`, and records that it is holomorphic, injective and
of Fubini–Study area `1`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.line`: the line `[x] ↦ [A x]` of an injective linear map
  `A : ℂ² → ℂⁿ⁺²`, as a continuous map from the Riemann sphere to `CPⁿ⁺¹`.

## Main results

* `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_line`: read in `ℙ ℂ (Fin (n + 2) → ℂ)`,
  the line of `A` is the map `Projectivization.map A`.
* `TauCeti.ComplexProjectiveSpace.mdifferentiable_line`: the line is holomorphic.
* `TauCeti.ComplexProjectiveSpace.injective_line`: the line is injective.
* `TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_line`: the line has Fubini–Study
  area `1`.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the lines of
  projective space).
-/

public section

open Function HomotopyGroup
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}

/-- **The line of an injective linear map** `A : ℂ² → ℂⁿ⁺²`: the map `[x] ↦ [A x]` from the Riemann
sphere to `CPⁿ⁺¹`, read through the identifications `OnePoint.equivProjectivization` of the Riemann
sphere with `ℙ ℂ (Fin 2 → ℂ)` and `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of
`CPⁿ⁺¹` with `ℙ ℂ (Fin (n + 2) → ℂ)`. -/
noncomputable def line (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Injective A) :
    C(OnePoint ℂ, ComplexProjectiveSpace (n + 1)) where
  toFun x := (homeomorphProjectivization (n + 1)).symm
    (Projectivization.map A hA (OnePoint.equivProjectivization ℂ x))
  continuous_toFun := (homeomorphProjectivization (n + 1)).symm.continuous.comp
    ((Projectivization.continuous_map hA A.continuous_of_finiteDimensional).comp
      OnePoint.continuous_equivProjectivization)

/-- **The line of `A` is the map of projective spaces induced by `A`**, read in
`ℙ ℂ (Fin (n + 2) → ℂ)`. This is the form in which the results on lines take a line. -/
@[simp]
theorem homeomorphProjectivization_line (hA : Injective A) (x : OnePoint ℂ) :
    homeomorphProjectivization (n + 1) (line A hA x) =
      Projectivization.map A hA (OnePoint.equivProjectivization ℂ x) := by
  simp [line]

/-- The line of `A` at `x` is the point of `CPⁿ⁺¹` corresponding to `[A x]`. -/
theorem line_apply (hA : Injective A) (x : OnePoint ℂ) :
    line A hA x = (homeomorphProjectivization (n + 1)).symm
      (Projectivization.map A hA (OnePoint.equivProjectivization ℂ x)) :=
  (rfl)

/-- **The line of an injective linear map is holomorphic**, of every order `r`, including the
analytic order `ω`. -/
theorem contMDiff_line (hA : Injective A) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) r (line A hA) :=
  (contMDiff_homeomorphProjectivization_symm r).comp
    ((Projectivization.contMDiff_map (m := 1) A hA r).comp
      (OnePoint.contMDiff_equivProjectivization.of_le le_top))

/-- **The line of an injective linear map is holomorphic.** -/
theorem mdifferentiable_line (hA : Injective A) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (line A hA) :=
  (contMDiff_line hA 1).mdifferentiable one_ne_zero

/-- **The line of an injective linear map is injective.** -/
theorem injective_line (hA : Injective A) : Injective (line A hA) :=
  (homeomorphProjectivization (n + 1)).symm.injective.comp
    ((Projectivization.map_injective A hA).comp (OnePoint.equivProjectivization ℂ).injective)

/-- **The line of an injective linear map has Fubini–Study area `1`.** -/
theorem sphereIntegral_fubiniStudyForm_line (hA : Injective A) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (line A hA OnePoint.infty)
      (map (line A hA) rfl ⟦riemannSphereSquare⟧) = 1 :=
  sphereIntegral_fubiniStudyForm_eq_one_of_eq_map hA (homeomorphProjectivization_line hA)

end TauCeti.ComplexProjectiveSpace
