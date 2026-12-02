/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UnitInterval
public import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Rotations of `(F × F, ω_std)` in the complex line of a unit vector

Let `F` be a real inner product space and `ω_std((a, b), (c, d)) = ⟪a, d⟫ - ⟪b, c⟫` the standard
symplectic form on `F × F` (`TauCeti.stdSymplecticForm`). Identify `F × F` with a complex vector
space by `(a, b) ↦ a + i b`. For a unit vector `u` of `F`, the rotation by an angle `θ` of the
complex line spanned by `(u, 0)` and `(0, u)`, fixing its orthogonal complement, is

`(a, b) ↦ (a + (cos θ - 1) ⟪u, a⟫ u - sin θ ⟪u, b⟫ u, b + (cos θ - 1) ⟪u, b⟫ u + sin θ ⟪u, a⟫ u)`

(`TauCeti.stdRotation`). It is a linear symplectomorphism of `(F × F, ω_std)`
(`TauCeti.stdSymplecticForm_stdRotation`), the rotations by `θ` and `θ'` compose to the rotation by
`θ + θ'` (`TauCeti.stdRotation_stdRotation`), and they depend continuously on the angle
(`TauCeti.continuous_stdRotation`).

The **half-turn** `θ = π` is the reflection `R` of `F` in the hyperplane orthogonal to `u`, acting
on both factors: `(a, b) ↦ (R a, R b)` (`TauCeti.stdRotation_pi_apply`). So
`t ↦ stdRotation u (π t)` is a path of linear symplectomorphisms from the identity to `R × R`.
The half-turn is an involution (`TauCeti.stdRotation_pi_apply_stdRotation_pi_apply`). It
preserves the coordinate Lagrangian `0 × F` (`TauCeti.stdRotation_pi_mem_prod_bot_top`) and acts
on the quotient `(F × F) ⧸ (0 × F) ≅ F` by `R`, of determinant `-1` (`Submodule.det_reflection`),
so no such path stays inside the stabilizer of `0 × F`. In a cotangent bundle, the vertical frames
along a loop reversing the orientations of the base can be chosen with monodromy `R × R`, and
correcting them by the half-turn makes them periodic.

Linear isometries `e : F ≃ F'` intertwine the rotations in the lines of `u` and `e u`
(`TauCeti.stdRotation_map_apply`).

## Main definitions

* `TauCeti.stdRotation hu θ`: the rotation by `θ` in the complex line of the unit vector `u`.

## Main results

* `TauCeti.stdSymplecticForm_stdRotation`: the rotations are symplectic.
* `TauCeti.stdRotation_stdRotation`, `TauCeti.stdRotation_trans`, `TauCeti.stdRotation_zero`,
  `TauCeti.stdRotation_symm`: they form a one-parameter group.
* `TauCeti.stdRotation_pi_apply`: the half-turn is the reflection in `u^⊥` on both factors, and
  `TauCeti.stdRotation_pi_mem_prod_bot_top`: it maps `0 × F` into itself.
* `TauCeti.continuous_stdRotation`: they depend continuously on the angle, and
  `TauCeti.continuous_stdRotation_pi_mul`: the half-turn path is continuous.
-/

public section

noncomputable section

open Real
open scoped InnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The rotation by `θ` in the complex line of `u`, as a continuous linear map of `F × F`, before
it is known to be invertible: `1 + (cos θ - 1) P + sin θ J P` for the projection
`P (a, b) = (⟪u, a⟫ u, ⟪u, b⟫ u)` and the complex structure `J (a, b) = (-b, a)`. -/
private def stdRotationCLM (u : F) (θ : ℝ) : F × F →L[ℝ] F × F :=
  1 + (cos θ - 1) • ((innerSL ℝ u).smulRight u).prodMap ((innerSL ℝ u).smulRight u) +
    sin θ • (-(((innerSL ℝ u).smulRight u).comp (ContinuousLinearMap.snd ℝ F F))).prod
      (((innerSL ℝ u).smulRight u).comp (ContinuousLinearMap.fst ℝ F F))

private theorem stdRotationCLM_apply (u : F) (θ : ℝ) (v : F × F) :
    stdRotationCLM u θ v =
      (v.1 + (cos θ - 1) • ⟪u, v.1⟫_ℝ • u - sin θ • ⟪u, v.2⟫_ℝ • u,
        v.2 + (cos θ - 1) • ⟪u, v.2⟫_ℝ • u + sin θ • ⟪u, v.1⟫_ℝ • u) := by
  ext <;> simp [stdRotationCLM, sub_eq_add_neg]

/-- The rotations by `θ'` and `θ` in the line of a unit vector compose to the rotation by
`θ' + θ`. -/
private theorem stdRotationCLM_apply_stdRotationCLM_apply {u : F} (hu : ‖u‖ = 1) (θ' θ : ℝ)
    (v : F × F) : stdRotationCLM u θ' (stdRotationCLM u θ v) = stdRotationCLM u (θ' + θ) v := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [stdRotationCLM_apply, inner_add_right, inner_sub_right, inner_smul_right, huu,
    cos_add, sin_add]
  ext <;> simp only <;> module

variable {u : F} (hu : ‖u‖ = 1)

/-- **The rotation by `θ` in the complex line of a unit vector `u`.** Identifying `F × F` with a
complex vector space by `(a, b) ↦ a + i b`, this is the multiplication by `e^{iθ}` on the complex
line spanned by `(u, 0)` and `(0, u)`, and the identity on its orthogonal complement:
`(a, b) ↦ (a + (cos θ - 1) ⟪u, a⟫ u - sin θ ⟪u, b⟫ u, b + (cos θ - 1) ⟪u, b⟫ u + sin θ ⟪u, a⟫ u)`.
Its inverse is the rotation by `-θ`. -/
def stdRotation (θ : ℝ) : (F × F) ≃L[ℝ] (F × F) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (stdRotationCLM u θ) (stdRotationCLM u (-θ))
    (ContinuousLinearMap.ext fun v ↦ by
      rw [ContinuousLinearMap.comp_apply, stdRotationCLM_apply_stdRotationCLM_apply hu,
        add_neg_cancel, stdRotationCLM_apply]
      simp)
    (ContinuousLinearMap.ext fun v ↦ by
      rw [ContinuousLinearMap.comp_apply, stdRotationCLM_apply_stdRotationCLM_apply hu,
        neg_add_cancel, stdRotationCLM_apply]
      simp)

/-- The rotation by `θ` in the line of `u`, on a vector `(a, b)`. -/
theorem stdRotation_apply (θ : ℝ) (v : F × F) :
    stdRotation hu θ v =
      (v.1 + (cos θ - 1) • ⟪u, v.1⟫_ℝ • u - sin θ • ⟪u, v.2⟫_ℝ • u,
        v.2 + (cos θ - 1) • ⟪u, v.2⟫_ℝ • u + sin θ • ⟪u, v.1⟫_ℝ • u) :=
  stdRotationCLM_apply u θ v

/-- The rotations by `θ'` and `θ` compose to the rotation by `θ' + θ`. -/
@[simp]
theorem stdRotation_stdRotation (θ' θ : ℝ) (v : F × F) :
    stdRotation hu θ' (stdRotation hu θ v) = stdRotation hu (θ' + θ) v :=
  stdRotationCLM_apply_stdRotationCLM_apply hu θ' θ v

/-- The rotations by `θ` and then `θ'` compose to the rotation by `θ' + θ`, as equivalences. -/
@[simp]
theorem stdRotation_trans (θ θ' : ℝ) :
    (stdRotation hu θ).trans (stdRotation hu θ') = stdRotation hu (θ' + θ) :=
  ContinuousLinearEquiv.ext <| funext <| stdRotation_stdRotation hu θ' θ

/-- The rotation by the angle `0` is the identity. -/
@[simp]
theorem stdRotation_zero : stdRotation hu 0 = ContinuousLinearEquiv.refl ℝ (F × F) :=
  ContinuousLinearEquiv.ext <| funext fun v ↦ by simp [stdRotation_apply]

/-- The inverse of the rotation by `θ` is the rotation by `-θ`. -/
@[simp]
theorem stdRotation_symm (θ : ℝ) : (stdRotation hu θ).symm = stdRotation hu (-θ) :=
  ContinuousLinearEquiv.ext <| funext fun v ↦ (stdRotation hu θ).symm_apply_eq.2 <| by
    rw [stdRotation_stdRotation, add_neg_cancel, stdRotation_zero,
      ContinuousLinearEquiv.refl_apply]

/-- **The rotations are symplectic**: they preserve the standard symplectic form of `F × F`. -/
theorem stdSymplecticForm_stdRotation (θ : ℝ) (v w : F × F) :
    stdSymplecticForm (stdRotation hu θ v) (stdRotation hu θ w) = stdSymplecticForm v w := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [stdRotation_apply, stdSymplecticForm_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, huu, RCLike.conj_to_real]
  rw [real_inner_comm u v.1, real_inner_comm u v.2]
  linear_combination (⟪u, v.1⟫_ℝ * ⟪u, w.2⟫_ℝ - ⟪u, v.2⟫_ℝ * ⟪u, w.1⟫_ℝ) * sin_sq_add_cos_sq θ

/-- **The rotations depend continuously on the angle**, as continuous linear maps. -/
theorem continuous_stdRotation :
    Continuous fun θ ↦ (stdRotation hu θ : F × F →L[ℝ] F × F) := by
  -- The rotation is `stdRotationCLM u θ` as a continuous linear map, a polynomial in `cos θ` and
  -- `sin θ` with constant coefficients.
  change Continuous fun θ ↦ stdRotationCLM u θ
  unfold stdRotationCLM
  fun_prop

/-- **The half-turn path** `t ↦ stdRotation u (π t)`, from the identity to the half-turn, is
continuous on the unit interval. -/
theorem continuous_stdRotation_pi_mul :
    Continuous fun t : unitInterval ↦ (stdRotation hu (π * t) : F × F →L[ℝ] F × F) :=
  (continuous_stdRotation hu).comp (continuous_const.mul continuous_subtypeVal)

/-- **The half-turn is the reflection in `u^⊥` on both factors**: the rotation by `π` in the line
of `u` is `(a, b) ↦ (R a, R b)` for the reflection `R` of `F` in the hyperplane orthogonal to
`u`. -/
theorem stdRotation_pi_apply (v : F × F) :
    stdRotation hu π v = ((ℝ ∙ u)ᗮ.reflection v.1, (ℝ ∙ u)ᗮ.reflection v.2) := by
  rw [stdRotation_apply, cos_pi, sin_pi, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    Submodule.reflection_singleton_apply, hu]
  ext <;> simp only <;> module

/-- The half-turn is an involution. Its priority is `high` so that `simp` uses it before the
composition law `stdRotation_stdRotation`, which would leave the rotation by `π + π`. -/
@[simp high]
theorem stdRotation_pi_apply_stdRotation_pi_apply (v : F × F) :
    stdRotation hu π (stdRotation hu π v) = v := by
  rw [stdRotation_stdRotation]
  simp [stdRotation_apply]

/-- **The half-turn preserves the coordinate Lagrangian `0 × F`**: it maps `0 × F` into itself. -/
theorem stdRotation_pi_mem_prod_bot_top (v : F × F) (hv : v ∈ (⊥ : Submodule ℝ F).prod ⊤) :
    stdRotation hu π v ∈ (⊥ : Submodule ℝ F).prod ⊤ := by
  rw [Submodule.mem_prod] at hv ⊢
  simp [stdRotation_apply, (Submodule.mem_bot ℝ).1 hv.1]

/-- **Isometries intertwine the rotations.** A linear isometry `e : F ≃ F'` carrying the unit vector
`u` to `u'` carries the rotation by `θ` in the line of `u` to the rotation by `θ` in the line of
`u'`. -/
theorem stdRotation_map_apply {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    {u' : F'} (hu' : ‖u'‖ = 1) (e : F ≃ₗᵢ[ℝ] F') (he : e u = u') (θ : ℝ) (v : F × F) :
    stdRotation hu' θ (e v.1, e v.2) = (e (stdRotation hu θ v).1, e (stdRotation hu θ v).2) := by
  subst he
  simp [stdRotation_apply, LinearIsometryEquiv.inner_map_map]

end TauCeti
