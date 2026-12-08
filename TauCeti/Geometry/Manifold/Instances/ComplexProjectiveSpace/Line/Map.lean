/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization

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
results can be applied to every injective `A`, and records that it is holomorphic and injective.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.line`: the line `[x] ↦ [A x]` of an injective linear map
  `A : ℂ² → ℂⁿ⁺²`, as a continuous map from the Riemann sphere to `CPⁿ⁺¹`.

## Main results

* `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_line`: read in `ℙ ℂ (Fin (n + 2) → ℂ)`,
  the line of `A` is the map `Projectivization.map A`.
* `TauCeti.ComplexProjectiveSpace.mdifferentiable_line`: the line is holomorphic.
* `TauCeti.ComplexProjectiveSpace.line_injective`: the line is injective.
* `TauCeti.ComplexProjectiveSpace.mem_range_line_iff`: the points of the line of `A` are the lines
  of `ℂⁿ⁺²` in the plane `range A`; so two lines have the same points exactly when their planes
  agree (`TauCeti.ComplexProjectiveSpace.range_line_eq_range_line_iff`).
* `TauCeti.ComplexProjectiveSpace.line_apply_smul`: reparametrizing the line of `A` by a Möbius
  transformation `g` gives the line of `A ∘ g`.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the lines of
  projective space).
-/

public section

open Function Set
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
theorem line_injective (hA : Injective A) : Injective (line A hA) :=
  (homeomorphProjectivization (n + 1)).symm.injective.comp
    ((Projectivization.map_injective A hA).comp (OnePoint.equivProjectivization ℂ).injective)

/-- **The points of a line.** A point `p` of `CPⁿ⁺¹` lies on the line of `A` exactly when it is a
line of the plane `range A` of `ℂⁿ⁺²`. -/
theorem mem_range_line_iff (hA : Injective A) (p : ComplexProjectiveSpace (n + 1)) :
    p ∈ range (line A hA) ↔
      (homeomorphProjectivization (n + 1) p).submodule ≤ LinearMap.range A := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    rw [homeomorphProjectivization_line, Projectivization.submodule_map]
    exact LinearMap.map_le_range
  obtain ⟨w, hw, hp⟩ : ∃ w hw, homeomorphProjectivization (n + 1) p = .mk ℂ w hw :=
    ⟨_, _, (Projectivization.mk_rep _).symm⟩
  rw [hp, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at h
  obtain ⟨v, rfl⟩ := h
  have hv : v ≠ 0 := by
    rintro rfl
    exact hw (map_zero A)
  refine ⟨(OnePoint.equivProjectivization ℂ).symm (.mk ℂ v hv),
    (homeomorphProjectivization (n + 1)).injective ?_⟩
  rw [homeomorphProjectivization_line, Equiv.apply_symm_apply, Projectivization.map_mk, hp]

/-- **Reparametrizing a line by a Möbius transformation gives a line.** Precomposing the line of
`A` with `g ∈ GL(2, ℂ)` acting on the Riemann sphere gives the line of `A ∘ g`. -/
theorem line_apply_smul (hA : Injective A) (g : GL (Fin 2) ℂ) (x : OnePoint ℂ) :
    line A hA (g • x) = line (A ∘ₗ Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) ℂ))
      (hA.comp (Matrix.mulVec_injective_of_isUnit (Units.isUnit g))) x := by
  apply (homeomorphProjectivization (n + 1)).injective
  rw [homeomorphProjectivization_line, homeomorphProjectivization_line,
    OnePoint.equivProjectivization_smul]
  generalize OnePoint.equivProjectivization ℂ x = q
  induction q using Projectivization.ind with | h v hv => ?_
  simp [Projectivization.map_mk]

/-- **Two lines have the same points exactly when their planes agree.** -/
theorem range_line_eq_range_line_iff {B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Injective A)
    (hB : Injective B) :
    range (line A hA) = range (line B hB) ↔ LinearMap.range A = LinearMap.range B := by
  refine ⟨fun h ↦ SetLike.ext fun w ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    have key (C : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hC : Injective C) :
        (homeomorphProjectivization (n + 1)).symm (.mk ℂ w hw) ∈ range (line C hC) ↔
          w ∈ LinearMap.range C := by
      rw [mem_range_line_iff, Homeomorph.apply_symm_apply, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
    rw [← key A hA, ← key B hB, h]
  · ext p
    rw [mem_range_line_iff, mem_range_line_iff, h]

end TauCeti.ComplexProjectiveSpace
