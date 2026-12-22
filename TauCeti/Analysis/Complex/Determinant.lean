/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# The real determinant of a complex dilation-rotation

Multiplication by `c : ℂ`, read as a real-linear map of the plane, has determinant `‖c‖ ^ 2`
(`ContinuousLinearMap.det_restrictScalars_smulRight_one`): it is the rotation by `arg c` scaled by
`‖c‖`, and a dilation of ratio `‖c‖` multiplies area by `‖c‖ ^ 2`. It is the continuous-linear
form, at the complex line, of `LinearMap.det_restrictScalars_eq_normSq`.

The map is written as `ContinuousLinearMap.smulRight 1 c` because that is the shape in which
`HasDerivAt.hasFDerivAt` presents the Fréchet derivative of a function of one complex variable, so
this is the Jacobian determinant of a complex differentiable map of the plane.

Complex conjugation reverses orientation: as a real-linear map it has determinant `-1`
(`Complex.det_conjCLE`), so composing with it negates a real determinant
(`ContinuousLinearMap.det_conjCLE_comp`). Together with the previous formula this gives the
Jacobian `-‖c‖ ^ 2` of an antiholomorphic map `z ↦ conj (f z)` with `f' z = c`. In terms of
orientations, conjugation carries every orientation of the plane to its opposite
(`Orientation.map_conjCLE_eq_neg`).

A two-form on the plane is a multiple of the oriented area `Im (conj v * v')`, by a positive factor
exactly when it is positive on the frame `(1, i)`, for instance when it tames multiplication by
`i`. So a real-linear map `T` of nonnegative determinant keeps such a form nonnegative on the
images of the pairs on which another such form is positive
(`ContinuousAlternatingMap.apply_map_nonneg_of_det_nonneg`): this is how a map of nonnegative
Jacobian pulls back an area form taming the complex structure of a Riemann surface to a
nonnegative one.
-/

public section

namespace ContinuousLinearMap

/-- **The Jacobian of a complex dilation-rotation.** Multiplication by `c : ℂ`, read as an
`ℝ`-linear map of the plane, has determinant `‖c‖ ^ 2`. -/
theorem det_restrictScalars_smulRight_one (c : ℂ) :
    ((smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [det, coe_restrictScalars, LinearMap.det_restrictScalars_eq_normSq,
    Complex.normSq_eq_norm_sq]
  simp [smulRight_one_eq_toSpanSingleton]

/-- Complex conjugation reverses orientation: composing a real-linear map of the plane with it
negates the determinant. -/
theorem det_conjCLE_comp (A : ℂ →L[ℝ] ℂ) :
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A).det = -A.det := by
  simp [det]

end ContinuousLinearMap

namespace ContinuousAlternatingMap

/-- **Maps of nonnegative Jacobian keep oriented areas nonnegative.** Let `ω` and `ω'` be two-forms
on the plane `ℂ`, positive and nonnegative respectively on the frame `(1, i)`. A real-linear map
`T` of the plane of nonnegative determinant sends every pair `(v, v')` with `ω(v, v') > 0` to a
pair with `ω'(T v, T v') ≥ 0`. -/
theorem apply_map_nonneg_of_det_nonneg (ω ω' : ℂ [⋀^Fin 2]→L[ℝ] ℝ)
    (hω : 0 < ω ![1, Complex.I]) (hω' : 0 ≤ ω' ![1, Complex.I]) {T : ℂ →L[ℝ] ℂ}
    (hT : 0 ≤ T.det) {v v' : ℂ} (h : 0 < ω ![v, v']) : 0 ≤ ω' ![T v, T v'] := by
  -- Both forms are multiples of the determinant in the basis `(1, i)`, positive on `(v, v')`.
  have hd : 0 < Complex.basisOneI.det ![v, v'] := by
    rw [ω.apply_eq_det_mul Complex.basisOneI, Complex.coe_basisOneI] at h
    exact pos_of_mul_pos_left h hω.le
  have hTv : ![T v, T v'] = (T : ℂ →ₗ[ℝ] ℂ) ∘ ![v, v'] := by
    ext i
    fin_cases i <;> rfl
  rw [ω'.apply_eq_det_mul Complex.basisOneI, Complex.coe_basisOneI, hTv,
    Complex.basisOneI.det_comp]
  exact mul_nonneg (mul_nonneg hT hd.le) hω'

end ContinuousAlternatingMap

namespace Complex

/-- Complex conjugation, as a real-linear map of the plane, has determinant `-1`. -/
@[simp]
theorem det_conjCLE : (conjCLE : ℂ →L[ℝ] ℂ).det = -1 := by
  simp [ContinuousLinearMap.det]

end Complex

namespace Orientation

/-- **Complex conjugation reverses the orientations of the plane.** Transporting an orientation of
`ℂ`, as a real vector space, along complex conjugation gives the opposite orientation. -/
theorem map_conjCLE_eq_neg {ι : Type*} [Fintype ι] (ω : Orientation ℝ ℂ ι)
    (h : Fintype.card ι = 2) :
    ω.map ι (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toLinearEquiv = -ω := by
  rw [map_eq_neg_iff_det_neg _ _ (by rw [h, Complex.finrank_real_complex])]
  have h : LinearMap.det ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 :=
    Complex.det_conjCLE
  rw [h]
  norm_num

end Orientation
