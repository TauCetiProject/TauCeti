/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Frame.Function
import TauCeti.Analysis.InnerProductSpace.Projection.Trace

/-!
# Frame functions on complex three-space

On the unit sphere, the shifted squared norm of the first coordinate has weight
and lower bound `-1/2`. Adding `1/2` gives the quadratic frame function of the first-coordinate
projection, of weight `1`. Subtracting half the identity from the projection recovers the
original function and gives an operator of trace `-1/2`. This example illustrates the passage
between bounded signed and nonnegative frame functions. The diagonal operator with
entries two, one, and zero gives a second example, of weight three.

## References

* A. M. Gleason, Measures on the Closed Subspaces of a Hilbert Space,
  Journal of Mathematics and Mechanics 6 (1957), §1, for the constant-shift argument.
-/

public section

open scoped InnerProductSpace

open LinearMap (quadraticFrameFunction isFrameFunction_quadratic)

namespace TauCeti

/-- The shifted squared norm of the first coordinate `‖v 0‖² - 1/2` on complex three-space. -/
noncomputable def firstCoordinateNormSqSubHalf (v : EuclideanSpace ℂ (Fin 3)) : ℝ :=
  ‖v 0‖ ^ 2 - 1 / 2

/-- Evaluation of the shifted squared norm of the first coordinate. -/
@[simp] theorem firstCoordinateNormSqSubHalf_apply (v : EuclideanSpace ℂ (Fin 3)) :
    firstCoordinateNormSqSubHalf v = ‖v 0‖ ^ 2 - 1 / 2 := (rfl)

/-- The shifted squared norm of the first coordinate is bounded below by `-1/2`. -/
theorem neg_half_le_firstCoordinateNormSqSubHalf (v : EuclideanSpace ℂ (Fin 3)) :
    -(1 / 2) ≤ firstCoordinateNormSqSubHalf v := by
  simpa only [firstCoordinateNormSqSubHalf_apply, zero_sub] using
    sub_le_sub_right (sq_nonneg ‖v 0‖) (1 / 2)

/-- Orthogonal projection onto the first coordinate line. -/
private noncomputable abbrev firstCoordinateProjection :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (Submodule.span ℂ {EuclideanSpace.single (0 : Fin 3) (1 : ℂ)}).starProjection.toLinearMap

/-- The first-coordinate projection induces the squared norm of the first coordinate. -/
private theorem quadraticFrameFunction_firstCoordinateProjection_apply
    (v : {x : EuclideanSpace ℂ (Fin 3) // ‖x‖ = 1}) :
    firstCoordinateProjection.quadraticFrameFunction v = ‖v.val 0‖ ^ 2 := by
  have hunit : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℂ)‖ = 1 := by simp
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using
    Submodule.quadraticFrameFunction_starProjection_unit_singleton_apply hunit v

/-- The first-coordinate projection has trace one. -/
private theorem trace_firstCoordinateProjection :
    firstCoordinateProjection.trace ℂ (EuclideanSpace ℂ (Fin 3)) = 1 := by
  rw [Submodule.trace_starProjection, finrank_span_singleton (by simp), Nat.cast_one]

/-- On unit vectors the shifted squared norm of the first coordinate is the quadratic form
of the projection onto the first coordinate line minus half the identity. -/
theorem firstCoordinateNormSqSubHalf_eq_quadraticFrameFunction
    (v : {x : EuclideanSpace ℂ (Fin 3) // ‖x‖ = 1}) :
    firstCoordinateNormSqSubHalf v.val =
      ((Submodule.span ℂ
        {EuclideanSpace.single (0 : Fin 3) (1 : ℂ)}).starProjection.toLinearMap -
        (1 / 2 : ℂ) • LinearMap.id).quadraticFrameFunction v := by
  simp only [(by norm_num : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ)), Complex.coe_smul,
    LinearMap.quadraticFrameFunction_sub, LinearMap.quadraticFrameFunction_smul,
    LinearMap.quadraticFrameFunction_id, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one, quadraticFrameFunction_firstCoordinateProjection_apply,
    firstCoordinateNormSqSubHalf_apply]

/-- The shifted first-coordinate projection has trace `-1/2`. -/
theorem trace_firstCoordinateProjection_sub_half_id :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      ((Submodule.span ℂ
        {EuclideanSpace.single (0 : Fin 3) (1 : ℂ)}).starProjection.toLinearMap -
        (1 / 2 : ℂ) • LinearMap.id) = -(1 / 2) := by
  norm_num [trace_firstCoordinateProjection, LinearMap.trace_id, -Submodule.trace_starProjection]

/-- The shifted squared norm of the first coordinate has frame weight `-1/2`. -/
theorem isFrameFunction_firstCoordinateNormSqSubHalf :
    IsFrameFunction (fun v : {x : EuclideanSpace ℂ (Fin 3) // ‖x‖ = 1} =>
      firstCoordinateNormSqSubHalf v.val) (-(1 / 2)) := by
  have hP : IsFrameFunction firstCoordinateProjection.quadraticFrameFunction 1 := by
    simpa only [trace_firstCoordinateProjection, Complex.one_re] using
      firstCoordinateProjection.isFrameFunction_quadratic
  convert hP.add_const (-(1 / 2)) using 1
  · funext v
    simp only [quadraticFrameFunction_firstCoordinateProjection_apply,
      firstCoordinateNormSqSubHalf_apply, sub_eq_add_neg]
  · norm_num

/-- Adding `1/2` to the shifted squared norm of the first coordinate gives frame weight `1`. -/
theorem isFrameFunction_firstCoordinateNormSqSubHalf_add_half :
    IsFrameFunction (fun v : {x : EuclideanSpace ℂ (Fin 3) // ‖x‖ = 1} =>
      firstCoordinateNormSqSubHalf v.val + 1 / 2) 1 := by
  convert isFrameFunction_firstCoordinateNormSqSubHalf.add_const (1 / 2) using 1
  norm_num

/-- The weight-three function is induced by the Hermitian matrix `diag(2, 1, 0)`. -/
private theorem quadraticFrameFunction_diagonal_two_one_zero
    (v : {v : EuclideanSpace ℂ (Fin 3) // ‖v‖ = 1}) :
    quadraticFrameFunction (Matrix.diagonal (![2, 1, 0] : Fin 3 → ℂ)).toEuclideanLin v =
      2 * ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 := by
  have hd : (fun i : Fin 3 => ((![2, 1, 0] : Fin 3 → ℝ) i : ℂ)) = ![2, 1, 0] := by
    funext i
    fin_cases i <;> norm_num
  simpa [hd, Fin.sum_univ_succ, inner_re_symm, mul_comm] using
    Matrix.re_inner_toEuclideanLin_diagonal_apply_self
      (![2, 1, 0] : Fin 3 → ℝ) v.val

/-- The operator inducing the weight-three example has trace three. -/
private theorem trace_diagonal_two_one_zero :
    (Matrix.diagonal (![2, 1, 0] : Fin 3 → ℂ)).toEuclideanLin.trace
      ℂ (EuclideanSpace ℂ (Fin 3)) = 3 := by
  norm_num [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_diagonal,
    Fin.sum_univ_succ]

/-- The unnormalized weight-three frame function on complex three-space. -/
theorem isFrameFunction_weight_three :
    IsFrameFunction (fun v : {v : EuclideanSpace ℂ (Fin 3) // ‖v‖ = 1} =>
      2 * ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2) 3 := by
  simpa only [isFrameFunction_iff, trace_diagonal_two_one_zero, Complex.re_ofNat,
    quadraticFrameFunction_diagonal_two_one_zero] using
    isFrameFunction_quadratic (Matrix.diagonal (![2, 1, 0] : Fin 3 → ℂ)).toEuclideanLin

end TauCeti
