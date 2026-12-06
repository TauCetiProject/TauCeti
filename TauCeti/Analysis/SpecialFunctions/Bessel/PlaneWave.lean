/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J
public import TauCeti.Geometry.Euclidean.Circle
public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial

/-!
# Bessel's integral for a plane wave on the circle

Integrating a plane wave against the positive character of order `n` gives the Bessel factor
`I ^ n * besselJ n (R * r)` times that character evaluated at the direction of translation.
For a polar motion acting on a Fourier mode, `fourierCoeff_exp_inner_mul_fourier_sub`
gives the coefficient of the resulting function, including the phase from the rotation.

The unit vector at an angle is given by `TauCeti.circleSphereHomeomorph`. The measure
`AddCircle.haarAddCircle` gives the circle mass one.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.3 and §4.1.5. A prior formalization is B. Braams' `lean-SFVK`,
`SFVK/MotionGroups/MatrixElements.lean`.
-/

public section

namespace TauCeti

open Complex MeasureTheory
open scoped Real InnerProductSpace

local instance planeWaveTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Bessel's integral for a plane wave of complex frequency `R` in direction `φ`, paired
with the positive Fourier character of order `n` against Haar probability measure. -/
theorem integral_exp_inner_fourier (R : ℂ) (r : ℝ) (φ : AddCircle (2 * π)) (n : ℤ) :
    ∫ ψ, exp (I * R * (⟪r • (circleSphereHomeomorph φ : EuclideanSpace ℝ (Fin 2)),
        (circleSphereHomeomorph ψ : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) * AddCircle.fourier n ψ
          ∂AddCircle.haarAddCircle =
      I ^ n * AddCircle.fourier n φ * besselJ n (R * r) := by
  rw [← integral_add_right_eq_self _ φ]
  simp only [real_inner_smul_left, inner_circleSphereHomeomorph, add_sub_cancel_right,
    ofReal_mul, fourier_apply_add, ← mul_assoc]
  rw [integral_mul_const, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage _ 0, zero_add]
  have hχ (θ : ℝ) : AddCircle.fourier n (θ : AddCircle (2 * π)) = exp (n * θ * I) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  simp only [Function.Periodic.lift_coe, hχ, mul_assoc I R (r : ℂ)]
  rw [integral_zero_two_pi_exp_I_mul_cos_mul_exp, real_smul]
  push_cast
  field_simp

/-- The `m`-th coefficient of the plane wave times the rotated `n`-th Fourier mode.
The Bessel order is `n - m`, while rotation by `α` contributes the character of order `-n`. -/
theorem fourierCoeff_exp_inner_mul_fourier_sub (R : ℂ) (r : ℝ) (φ α : AddCircle (2 * π))
    (m n : ℤ) :
    AddCircle.fourierCoeff (fun ψ ↦
        exp (I * R * (⟪r • (circleSphereHomeomorph φ : EuclideanSpace ℝ (Fin 2)),
          (circleSphereHomeomorph ψ : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) *
            AddCircle.fourier n (ψ - α)) m =
      I ^ (n - m) * AddCircle.fourier (n - m) φ * besselJ (n - m : ℤ) (R * r) *
        AddCircle.fourier (-n) α := by
  rw [AddCircle.fourierCoeff, ← integral_exp_inner_fourier, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ψ
  rw [smul_eq_mul, fourier_apply_sub, sub_eq_add_neg, AddCircle.fourier_add]
  ring

end TauCeti
