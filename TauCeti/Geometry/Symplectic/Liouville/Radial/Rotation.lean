/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Contact velocity under scalar rotation

On the unit sphere of a complex inner product space, a time-dependent scalar rotation
adds half its angular speed to the contact velocity of a moving point. In the complex
plane this gives the same contact velocity at both ends of the rotating imaginary axis,
even though their ambient velocities are opposite.
-/

public section

open Complex TauCeti

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
variable {θ : ℝ → ℝ} {t a : ℝ}

/-- Rotating a curve by a time-dependent complex phase changes its radial Liouville velocity
by half the angular speed times the squared distance to the origin. -/
theorem HasDerivAt.radialPrimitive_imInnerSymplecticForm_apply_deriv_circleMap_smul
    (hθ : HasDerivAt θ a t) {z : ℝ → E} (hz : DifferentiableAt ℝ z t) :
    (imInnerSymplecticForm E).radialPrimitive.val (circleMap 0 1 (θ t) • z t)
      ![_root_.deriv (F := E) (fun s ↦ circleMap 0 1 (θ s) • z s) t] =
    (imInnerSymplecticForm E).radialPrimitive.val (z t) ![_root_.deriv (F := E) z t] +
      a * ‖z t‖ ^ 2 / 2 := by
  let u := circleMap 0 1 (θ t)
  have hu : ‖u‖ = 1 := by simp [u, norm_circleMap_zero]
  have hd : HasDerivAt (fun s ↦ circleMap 0 1 (θ s) • z s)
      (u • _root_.deriv z t + (a • (u * I)) • z t) t :=
    HasDerivAt.smul (HasDerivAt.scomp t (hasDerivAt_circleMap 0 1 (θ t)) hθ) hz.hasDerivAt
  have hvel : _root_.deriv (fun s ↦ circleMap 0 1 (θ s) • z s) t =
      u • (_root_.deriv z t + a • (I • z t)) := by
    rw [hd.deriv, smul_assoc, mul_smul, smul_comm a u, smul_add]
  have heval (x v : E) : (imInnerSymplecticForm E).radialPrimitive.val x ![v] =
      2⁻¹ * imInnerSymplecticForm E x v :=
    SymplecticForm.radialPrimitive_apply _ x v
  have hinv (v : E) : imInnerSymplecticForm E (u • z t) (u • v) =
      imInnerSymplecticForm E (z t) v :=
    imInnerSymplecticForm_circle_smul ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ (z t) v
  rw [heval, heval, hvel, hinv]
  simp only [imInnerSymplecticForm_apply_eq_real_inner, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, norm_I, one_mul]
  ring

/-- Rotating a fixed unit vector with angular speed `a` gives a velocity on which the
radial Liouville form takes the value `a / 2`. -/
theorem HasDerivAt.radialPrimitive_imInnerSymplecticForm_apply_deriv_circleMap_smul_const
    (hθ : HasDerivAt θ a t) {z : E} (hz : ‖z‖ = 1) :
    (imInnerSymplecticForm E).radialPrimitive.val (circleMap 0 1 (θ t) • z)
      ![_root_.deriv (F := E) (fun s ↦ circleMap 0 1 (θ s) • z) t] = a / 2 := by
  have hzero : (imInnerSymplecticForm E).radialPrimitive.val z ![(0 : E)] = 0 := by
    refine (SymplecticForm.radialPrimitive_apply _ z (0 : E)).trans ?_
    simp
  simpa [hzero, hz] using
    hθ.radialPrimitive_imInnerSymplecticForm_apply_deriv_circleMap_smul
      (differentiableAt_const z)

/-- At either endpoint of a line through zero on the unit circle, the radial Liouville
form on the velocity of rotation with angular speed `a` is `a / 2`. In particular the ends
`I` and `-I` of the imaginary axis both move positively for `a > 0`. -/
theorem HasDerivAt.radialPrimitive_stdComplexSymplecticForm_apply_deriv_circleMap_mul_const
    (hθ : HasDerivAt θ a t) {z : ℂ} (hz : ‖z‖ = 1) :
    stdComplexSymplecticForm.radialPrimitive.val (circleMap 0 1 (θ t) * z)
      ![_root_.deriv (F := ℂ) (fun s ↦ circleMap 0 1 (θ s) * z) t] = a / 2 := by
  simpa only [imInnerSymplecticForm_complex, smul_eq_mul] using
    hθ.radialPrimitive_imInnerSymplecticForm_apply_deriv_circleMap_smul_const hz
