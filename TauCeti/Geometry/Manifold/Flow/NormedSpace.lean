/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Geometry.Manifold.Flow.Complete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Maximal flows on normed spaces

The maximal flow of a constant field on a real normed space is translation, and the maximal flow
of the multiple `x ↦ c • x` of the position field is the dilation `x ↦ e^(c t) • x`. On the real
plane `ℝ × ℝ`, the field `(x, y) ↦ (-ω y, ω x)` generates counterclockwise rotation through angle
`ω t`. On a real Banach space, the flow of a bounded linear field `x ↦ A x` is `x ↦ exp (t • A) x`.
All these fields are complete, so these formulas describe the actual maximal flows at every
time, not just locally or at points where their totalized values happen to be defined.

The statements use the standard model `𝓘(ℝ, E)`, identifying its tangent fibers with `E`.
No completeness or finite-dimensionality assumption is needed for translation and dilation. The
exponential of an operator needs `E` to be complete.
On a real Banach space a globally Lipschitz field is complete
(`LipschitzWith.isCompleteVectorField`). Its maximal flow agrees with the global flow
given by the Lipschitz ODE theory (`LipschitzWith.flowOf_eq_flowOfLipschitz`), even when the
field is not differentiable.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 9 (integral curves and flows).
-/

public section

open Set
open scoped Manifold NNReal

namespace TauCeti

/-- A globally Lipschitz field on a real Banach space is complete. Each orbit of the
Lipschitz flow provides a global solution through its starting point. -/
theorem _root_.LipschitzWith.isCompleteVectorField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) :
    IsCompleteVectorField (I := 𝓘(ℝ, E)) v :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨fun t ↦ flowOfLipschitz v hv t x, (flowOfLipschitz v hv).map_zero_apply x,
      isMIntegralCurve_iff_isIntegralCurve.mpr (isIntegralCurve_flowOfLipschitz hv x)⟩

/-- **The maximal flow of a globally Lipschitz field on a Banach space** agrees at every time
with the global flow given by the Lipschitz ODE theory. -/
theorem _root_.LipschitzWith.flowOf_eq_flowOfLipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (t : ℝ) :
    flowOf (I := 𝓘(ℝ, E)) v t = flowOfLipschitz v hv t := by
  funext x
  have ht := hv.isCompleteVectorField.mem_maximalIntegralCurveInterval x t
  obtain ⟨γ, a, b, hγ, hx, h0, ht', heq⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  refine (flowOf_apply (I := 𝓘(ℝ, E)) v t x).trans (heq.trans ?_)
  rw [← hx]
  exact eq_flowOfLipschitz_of_isIntegralCurveOn hv (isMIntegralCurveOn_iff_isIntegralCurveOn.mp hγ)
    (ordConnected_Ioo.uIcc_subset h0 ht')

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A line with velocity `v` is an integral curve of the constant field `v`. -/
theorem isMIntegralCurve_translation (v x : E) :
    IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t : ℝ ↦ x + t • v) (fun _ ↦ v) := by
  intro t
  have h : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  exact h.hasFDerivAt.hasMFDerivAt

/-- Every constant vector field on a real normed space is complete. -/
theorem isCompleteVectorField_const (v : E) :
    IsCompleteVectorField (I := 𝓘(ℝ, E)) (fun _ : E ↦ v) := by
  refine (isCompleteVectorField_iff_exists_isMIntegralCurve (I := 𝓘(ℝ, E))
    (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)).mpr fun x ↦ ?_
  exact ⟨fun t ↦ x + t • v, by simp, isMIntegralCurve_translation v x⟩

/-- The maximal flow of a constant field is translation by time times its velocity. -/
@[simp]
theorem flowOf_const (v : E) (t : ℝ) (x : E) :
    flowOf (I := 𝓘(ℝ, E)) (fun _ : E ↦ v) t x = x + t • v := by
  simpa only [zero_smul, add_zero] using
    (isMIntegralCurve_translation v x).flowOf_eq
      (fun _ ↦ contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const _) t

end Translation

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve `t ↦ e^(c t) • x` is an integral curve of the field `x ↦ c • x`. -/
theorem isMIntegralCurve_dilation (c : ℝ) (x : E) :
    IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t : ℝ ↦ Real.exp (c * t) • x) (fun y ↦ c • y) := by
  intro t
  have h : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s) • x) (c • Real.exp (c * t) • x) t := by
    simpa only [id_eq, mul_one, mul_comm _ c, mul_smul] using
      (((hasDerivAt_id t).const_mul c).exp).smul_const x
  exact h.hasFDerivAt.hasMFDerivAt

/-- The multiple `x ↦ c • x` of the position field is a smooth tangent section, at every
regularity. -/
theorem contMDiff_dilation (c : ℝ) (n : WithTop ENat) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent n
      (fun y : E ↦ (⟨y, c • y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.smul contDiff_id)

/-- Every multiple `x ↦ c • x` of the position field on a real normed space is complete. -/
theorem isCompleteVectorField_dilation (c : ℝ) :
    IsCompleteVectorField (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y) := by
  refine (isCompleteVectorField_iff_exists_isMIntegralCurve (contMDiff_dilation c 1)).mpr
    fun x ↦ ⟨_, by simp, isMIntegralCurve_dilation c x⟩

/-- The maximal flow of the field `x ↦ c • x` is the dilation by `e^(c t)`. -/
@[simp]
theorem flowOf_dilation (c t : ℝ) (x : E) :
    flowOf (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y) t x = Real.exp (c * t) • x := by
  simpa only [mul_zero, Real.exp_zero, one_smul] using
    (isMIntegralCurve_dilation c x).flowOf_eq
      (fun _ ↦ contMDiff_dilation c 1 _) t

end Dilation

section Linear

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The curve `t ↦ exp (t • A) x` is an integral curve of the linear field `x ↦ A x`. -/
theorem _root_.ContinuousLinearMap.isMIntegralCurve_exp_smul_apply (A : E →L[ℝ] E) (x : E) :
    IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t : ℝ ↦ exp (t • A) x) (fun y ↦ A y) := by
  intro t
  have h := A.hasDerivAt_exp_smul_apply t x
  rw [← A.apply_exp_smul_apply] at h
  exact h.hasFDerivAt.hasMFDerivAt

/-- Every bounded linear vector field on a real Banach space is complete. -/
theorem _root_.ContinuousLinearMap.isCompleteVectorField (A : E →L[ℝ] E) :
    IsCompleteVectorField (I := 𝓘(ℝ, E)) (fun y : E ↦ A y) :=
  A.lipschitzWith.isCompleteVectorField

/-- The maximal flow of the linear field `x ↦ A x` is the exponential `x ↦ exp (t • A) x`. -/
@[simp]
theorem _root_.ContinuousLinearMap.flowOf_apply (A : E →L[ℝ] E) (t : ℝ) (x : E) :
    flowOf (I := 𝓘(ℝ, E)) (fun y : E ↦ A y) t x = exp (t • A) x := by
  simpa using
    (A.isMIntegralCurve_exp_smul_apply x).flowOf_eq (fun _ ↦ A.contMDiff_vectorField 1 _) t

end Linear

section Rotation

/-- The standard trigonometric parametrization of a rotating point is an integral curve of
`(x, y) ↦ (-ω y, ω x)`. Positive angular velocity gives counterclockwise rotation. -/
theorem isMIntegralCurve_planarRotation (ω : ℝ) (p : ℝ × ℝ) :
    IsMIntegralCurve (I := 𝓘(ℝ, ℝ × ℝ))
      (fun t : ℝ ↦ (Real.cos (ω * t) * p.1 - Real.sin (ω * t) * p.2,
        Real.sin (ω * t) * p.1 + Real.cos (ω * t) * p.2))
      (fun q ↦ (-(ω * q.2), ω * q.1)) := by
  intro t
  have hc := ((hasDerivAt_id t).const_mul ω).cos
  have hs := ((hasDerivAt_id t).const_mul ω).sin
  have hfst := (hc.mul_const p.1).sub (hs.mul_const p.2)
  have hsnd := (hs.mul_const p.1).add (hc.mul_const p.2)
  exact ((hfst.prodMk hsnd).congr_deriv (by ext <;> simp <;> ring)).hasFDerivAt.hasMFDerivAt

/-- The rotation field is a smooth tangent section, at every regularity. -/
theorem contMDiff_planarRotation (ω : ℝ) (n : WithTop ENat) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent n
      (fun q : ℝ × ℝ ↦ (⟨q, (-(ω * q.2), ω * q.1)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
  contMDiff_vectorSpace_iff_contDiff.mpr
    ((contDiff_const.mul contDiff_snd).neg.prodMk (contDiff_const.mul contDiff_fst))

/-- The planar rotation field is complete, including at angular velocity zero. -/
theorem isCompleteVectorField_planarRotation (ω : ℝ) :
    IsCompleteVectorField (I := 𝓘(ℝ, ℝ × ℝ))
      (fun q : ℝ × ℝ ↦ (-(ω * q.2), ω * q.1)) := by
  refine (isCompleteVectorField_iff_exists_isMIntegralCurve
    (contMDiff_planarRotation ω 1)).mpr fun p ↦ ?_
  exact ⟨_, by simp, isMIntegralCurve_planarRotation ω p⟩

/-- The maximal flow of the planar rotation field is rotation through angle `ω t`. -/
@[simp]
theorem flowOf_planarRotation (ω t : ℝ) (p : ℝ × ℝ) :
    flowOf (I := 𝓘(ℝ, ℝ × ℝ)) (fun q : ℝ × ℝ ↦ (-(ω * q.2), ω * q.1)) t p =
      (Real.cos (ω * t) * p.1 - Real.sin (ω * t) * p.2,
        Real.sin (ω * t) * p.1 + Real.cos (ω * t) * p.2) := by
  simpa only [mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero,
    zero_add, Prod.mk.eta] using
    (isMIntegralCurve_planarRotation ω p).flowOf_eq
      (fun _ ↦ contMDiff_planarRotation ω 1 _) t

/-- At angular velocity one, the point `(1, 0)` reaches `(0, 1)` at time `π / 2`, fixing the
orientation and time normalization of the rotation formula. -/
theorem flowOf_planarRotation_pi_div_two :
    flowOf (I := 𝓘(ℝ, ℝ × ℝ)) (fun q : ℝ × ℝ ↦ (-q.2, q.1)) (Real.pi / 2) (1, 0) =
      (0, 1) := by
  simpa only [one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero,
    sub_zero, add_zero] using flowOf_planarRotation 1 (Real.pi / 2) (1, 0)

end Rotation

end TauCeti
