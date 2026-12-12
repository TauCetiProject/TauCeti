/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.CrossProduct

/-!
# Rodrigues' rotation formula

For a unit vector `u` of `ℝ³` and an angle `θ`, the rotation of a vector `x` by the angle `θ`
about the axis `u` is given by Rodrigues' formula

`x + sin θ (u × x) + (1 - cos θ) (u × (u × x))`

(`TauCeti.rodriguesRotation`). This file records the facts about it used to recognise rotations as
flows: it is the identity at angle `0`, it is smooth, it preserves the dot product of a vector
with itself, at angular speed `a` it solves the linear equation `x' = (a u) × x`, and a vector is
fixed by it exactly when `cos θ = 1` or the vector lies on the axis.

## Main definitions

* `TauCeti.rodriguesRotation u θ x`: the rotation of `x` by the angle `θ` about `u`, by
  Rodrigues' formula.

## Main results

* `TauCeti.contDiff_rodriguesRotation`: the rotation is smooth jointly in the angle and the
  vector.
* `TauCeti.rodriguesRotation_dotProduct_self`: the rotation preserves `x ⬝ᵥ x`.
* `TauCeti.hasDerivAt_rodriguesRotation`: the rotation at angular speed `a` solves
  `x' = (a u) × x`.
* `TauCeti.rodriguesRotation_eq_self_iff`: a vector is fixed exactly when `cos θ = 1` or the
  vector lies on the axis.

## References

* O. Rodrigues, *Des lois géométriques qui régissent les déplacements d'un système solide dans
  l'espace*, J. Math. Pures Appl. 5 (1840), 380–440.
-/

public section

noncomputable section

open Matrix Real

namespace TauCeti

variable {u : Fin 3 → ℝ}

/-- The rotation of `x` by the angle `θ` about the unit vector `u`, by Rodrigues' formula
`x + sin θ (u × x) + (1 - cos θ) (u × (u × x))`. -/
def rodriguesRotation (u : Fin 3 → ℝ) (θ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  x + sin θ • (u ⨯₃ x) + (1 - cos θ) • (u ⨯₃ (u ⨯₃ x))

/-- Rodrigues' formula for the rotation of `x` by the angle `θ` about `u`. -/
theorem rodriguesRotation_def (u : Fin 3 → ℝ) (θ : ℝ) (x : Fin 3 → ℝ) :
    rodriguesRotation u θ x = x + sin θ • (u ⨯₃ x) + (1 - cos θ) • (u ⨯₃ (u ⨯₃ x)) := by
  rw [rodriguesRotation]

/-- The rotation of angle `0` is the identity. -/
@[simp]
theorem rodriguesRotation_zero (u x : Fin 3 → ℝ) : rodriguesRotation u 0 x = x := by
  simp [rodriguesRotation_def]

/-- The rotation about `u` is smooth jointly in the angle and the rotated vector. -/
@[fun_prop]
theorem contDiff_rodriguesRotation (u : Fin 3 → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℝ × (Fin 3 → ℝ) ↦ rodriguesRotation u p.1 p.2 := by
  have hu : ContDiff ℝ n (u ⨯₃ ·) := (LinearMap.toContinuousLinearMap (crossProduct u)).contDiff
  simp only [rodriguesRotation_def]
  fun_prop

/-- Crossing the rotated vector with the axis. -/
theorem cross_rodriguesRotation (hu : u ⬝ᵥ u = 1) (θ : ℝ) (x : Fin 3 → ℝ) :
    u ⨯₃ rodriguesRotation u θ x = cos θ • (u ⨯₃ x) + sin θ • (u ⨯₃ (u ⨯₃ x)) := by
  simp only [rodriguesRotation_def, map_add, map_smul, cross_cross_cross_left_eq_neg_smul, hu,
    one_smul]
  module

/-- The rotation about `u` at angular speed `a` solves `x' = (a u) × x`. -/
theorem hasDerivAt_rodriguesRotation (hu : u ⬝ᵥ u = 1) (x : Fin 3 → ℝ) (a t : ℝ) :
    HasDerivAt (fun s ↦ rodriguesRotation u (a * s) x)
      ((a • u) ⨯₃ rodriguesRotation u (a * t) x) t := by
  have hθ : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h := ((hasDerivAt_const t x).add ((hθ.sin).smul_const (u ⨯₃ x))).add
    ((hθ.cos.const_sub 1).smul_const (u ⨯₃ (u ⨯₃ x)))
  convert h using 1
  · funext s
    simp only [rodriguesRotation_def, Pi.add_apply]
  · rw [map_smul, LinearMap.smul_apply, cross_rodriguesRotation hu]
    module

/-- The rotation preserves the dot product of a vector with itself. -/
theorem rodriguesRotation_dotProduct_self (hu : u ⬝ᵥ u = 1) (θ : ℝ) (x : Fin 3 → ℝ) :
    rodriguesRotation u θ x ⬝ᵥ rodriguesRotation u θ x = x ⬝ᵥ x := by
  -- Put `w = u × x`, `N = w ⬝ w`; then `x ⬝ (u × w) = -N` and `(u × w) ⬝ (u × w) = N`.
  have hxw : x ⬝ᵥ u ⨯₃ x = 0 := dot_cross_self u x
  have hww : u ⨯₃ x ⬝ᵥ u ⨯₃ (u ⨯₃ x) = 0 := dot_cross_self u _
  have hN : u ⨯₃ x ⬝ᵥ u ⨯₃ x = x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2 := by
    rw [cross_dot_cross, hu, dotProduct_comm x u]; ring
  have hxv : x ⬝ᵥ u ⨯₃ (u ⨯₃ x) = (u ⬝ᵥ x) ^ 2 - x ⬝ᵥ x := by
    rw [cross_cross_eq_smul_sub_smul', hu, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_comm x u, smul_eq_mul, smul_eq_mul]; ring
  have hvv : u ⨯₃ (u ⨯₃ x) ⬝ᵥ u ⨯₃ (u ⨯₃ x) = x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2 := by
    rw [cross_dot_cross, hu, dot_self_cross, hN]; ring
  simp only [rodriguesRotation_def, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (u ⨯₃ x) x, dotProduct_comm (u ⨯₃ (u ⨯₃ x)) x,
    dotProduct_comm (u ⨯₃ (u ⨯₃ x)) (u ⨯₃ x), hxw, hww, hN, hxv, hvv]
  linear_combination (x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2) * sin_sq_add_cos_sq θ

/-- A vector is fixed by the rotation of angle `θ` about `u` exactly when `cos θ = 1` or the
vector lies on the axis. -/
theorem rodriguesRotation_eq_self_iff (hu : u ⬝ᵥ u = 1) (θ : ℝ) (x : Fin 3 → ℝ) :
    rodriguesRotation u θ x = x ↔ cos θ = 1 ∨ u ⨯₃ x = 0 := by
  have hww : u ⨯₃ x ⬝ᵥ u ⨯₃ (u ⨯₃ x) = 0 := dot_cross_self u _
  have hvv : u ⨯₃ (u ⨯₃ x) ⬝ᵥ u ⨯₃ (u ⨯₃ x) = u ⨯₃ x ⬝ᵥ u ⨯₃ x := by
    rw [cross_dot_cross, hu, dot_self_cross]; ring
  rw [rodriguesRotation_def, add_assoc, add_eq_left]
  constructor
  · intro h
    by_cases hw : u ⨯₃ x = 0
    · exact Or.inr hw
    left
    have hN : u ⨯₃ x ⬝ᵥ u ⨯₃ x ≠ 0 := fun h0 ↦ hw (dotProduct_self_eq_zero.1 h0)
    -- Dotting the equation with `u × (u × x)` leaves `(1 - cos θ) N = 0`.
    have h2 := congrArg (fun y ↦ u ⨯₃ (u ⨯₃ x) ⬝ᵥ y) h
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero,
      dotProduct_comm (u ⨯₃ (u ⨯₃ x)) (u ⨯₃ x), hww, hvv] at h2
    have h3 : (1 - cos θ) * (u ⨯₃ x ⬝ᵥ u ⨯₃ x) = 0 := by linarith
    linarith [(mul_eq_zero.1 h3).resolve_right hN]
  · rintro (h | h)
    · have hs : sin θ = 0 := by nlinarith [sin_sq_add_cos_sq θ]
      simp [hs, h]
    · simp [h]

end TauCeti
