/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Frame.Function
import TauCeti.Analysis.InnerProductSpace.Projection.Trace

/-!
# A signed frame function on complex three-space

On the unit sphere of complex three-space the signed coordinate-square function has weight
and lower bound `-1/2`. Adding `1/2` gives the quadratic frame function of the first-coordinate
projection, of weight `1`. Subtracting half the identity from the projection recovers the
original function and gives an operator of trace `-1/2`. This example illustrates the passage
between bounded signed and nonnegative frame functions.

## References

* A. M. Gleason, Measures on the Closed Subspaces of a Hilbert Space,
  Journal of Mathematics and Mechanics 6 (1957), §1, for the constant-shift argument.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- The signed coordinate-square function `‖v 0‖² - 1/2` on complex three-space. -/
noncomputable def signedCoordinateSquare (v : EuclideanSpace ℂ (Fin 3)) : ℝ :=
  ‖v 0‖ ^ 2 - 1 / 2

/-- Evaluation of the signed coordinate-square function. -/
@[simp] theorem signedCoordinateSquare_apply (v : EuclideanSpace ℂ (Fin 3)) :
    signedCoordinateSquare v = ‖v 0‖ ^ 2 - 1 / 2 := (rfl)

/-- The signed coordinate-square function is bounded below by `-1/2` on all vectors. -/
theorem neg_half_le_signedCoordinateSquare (v : EuclideanSpace ℂ (Fin 3)) :
    -(1 / 2) ≤ signedCoordinateSquare v := by
  simpa only [signedCoordinateSquare_apply, zero_sub] using
    sub_le_sub_right (sq_nonneg ‖v 0‖) (1 / 2)

/-- The first-coordinate projection induces the squared norm of the first coordinate. -/
private theorem quadraticFrameFunction_firstCoordinateProjection_apply
    (v : {x : EuclideanSpace ℂ (Fin 3) // ‖x‖ = 1}) :
    LinearMap.quadraticFrameFunction (Submodule.span ℂ
      {EuclideanSpace.single (0 : Fin 3) (1 : ℂ)}).starProjection.toLinearMap v =
        ‖v.val 0‖ ^ 2 := by
  have hunit : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℂ)‖ = 1 := by simp
  rw [LinearMap.quadraticFrameFunction_apply, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_unit_singleton ℂ hunit]
  simp [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    Complex.mul_conj', ← Complex.ofReal_pow]

private theorem trace_firstCoordinateProjection :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3)) (Submodule.span ℂ
      {EuclideanSpace.single (0 : Fin 3) (1 : ℂ)}).starProjection.toLinearMap = 1 := by
  rw [Submodule.trace_starProjection, finrank_span_singleton (by simp)]
  norm_num

/-- Adding `1/2` to the signed coordinate-square function gives frame weight `1`. -/
theorem isFrameFunction_signedCoordinateSquare_add_half :
    IsFrameFunction (fun v : {x : EuclideanSpace ℂ (Fin 3) // ‖x‖ = 1} =>
      signedCoordinateSquare v.val + 1 / 2) 1 := by
  let P := (Submodule.span ℂ
    {EuclideanSpace.single (0 : Fin 3) (1 : ℂ)}).starProjection.toLinearMap
  have hfun : (fun v => signedCoordinateSquare v.val + 1 / 2) = P.quadraticFrameFunction := by
    funext v
    simp only [P, signedCoordinateSquare_apply, sub_add_cancel,
      quadraticFrameFunction_firstCoordinateProjection_apply]
  have htrace : LinearMap.trace ℂ _ P = 1 := trace_firstCoordinateProjection
  rw [hfun]
  simpa only [htrace, Complex.one_re] using P.isFrameFunction_quadratic

/-- On unit vectors the signed coordinate-square function is the quadratic form of the
projection onto the first coordinate line minus half the identity. -/
theorem signedCoordinateSquare_eq_quadraticFrameFunction
    (v : {x : EuclideanSpace ℂ (Fin 3) // ‖x‖ = 1}) :
    signedCoordinateSquare v.val =
      ((Submodule.span ℂ
        {EuclideanSpace.single (0 : Fin 3) (1 : ℂ)}).starProjection.toLinearMap -
        (1 / 2 : ℂ) • LinearMap.id).quadraticFrameFunction v := by
  simp only [LinearMap.quadraticFrameFunction_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_sub_right, map_sub, inner_smul_right,
    inner_self_eq_norm_sq_to_K, v.property]
  rw [← LinearMap.quadraticFrameFunction_apply,
    quadraticFrameFunction_firstCoordinateProjection_apply]
  norm_num

/-- The shifted first-coordinate projection has trace `-1/2`. -/
theorem trace_firstCoordinateProjection_sub_half_id :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      ((Submodule.span ℂ
        {EuclideanSpace.single (0 : Fin 3) (1 : ℂ)}).starProjection.toLinearMap -
        (1 / 2 : ℂ) • LinearMap.id) = -(1 / 2) := by
  rw [map_sub, map_smul, trace_firstCoordinateProjection, LinearMap.trace_id]
  norm_num

/-- The signed coordinate-square function has frame weight `-1/2`. -/
theorem isFrameFunction_signedCoordinateSquare :
    IsFrameFunction (fun v : {x : EuclideanSpace ℂ (Fin 3) // ‖x‖ = 1} =>
      signedCoordinateSquare v.val) (-(1 / 2)) := by
  let T := (Submodule.span ℂ
    {EuclideanSpace.single (0 : Fin 3) (1 : ℂ)}).starProjection.toLinearMap -
      (1 / 2 : ℂ) • LinearMap.id
  have hfun : (fun v => signedCoordinateSquare v.val) = T.quadraticFrameFunction :=
    funext signedCoordinateSquare_eq_quadraticFrameFunction
  have htrace : LinearMap.trace ℂ _ T = -(1 / 2) := trace_firstCoordinateProjection_sub_half_id
  have hre : (-(1 / 2) : ℂ).re = -(1 / 2) := by norm_num
  rw [hfun]
  simpa only [htrace, hre] using T.isFrameFunction_quadratic

end TauCeti
