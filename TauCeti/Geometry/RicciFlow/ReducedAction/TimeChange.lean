/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
import TauCeti.Geometry.Manifold.Riemannian.Curve.Reparametrization

/-!
# Time change of the reduced action

A square-time change of variables puts the actions of competitors of different durations
on the same interval. The kinetic and scalar contributions rescale separately.
-/

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

private theorem mul_regularizedReducedActionDensity_comp_div (T : ℝ) (α : ℝ → M)
    {r : ℝ} (hr : 0 < r) (s : ℝ) :
    r * regularizedReducedActionDensity g T (fun u ↦ α (u / r)) (r * s) =
      (g (T - (r * s) ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) /
        (2 * r) + 2 * r ^ 3 * s ^ 2 * (g (T - (r * s) ^ 2)).scalarCurvature (α s) := by
  have hpair := (g (T - (r * s) ^ 2)).toRiemannianMetric.inner_curveVelocity_comp_div α r (r * s)
  simp only [ContMDiffRiemannianMetric.toRiemannianMetric_inner] at hpair
  simp only [regularizedReducedActionDensity_def, hpair]
  rw [mul_div_cancel_left₀ s hr.ne']
  field_simp [hr.ne']

/-- Under a positive square-time dilation, the regularized action is evaluated on the original
interval with kinetic coefficient `1 / (2 * r)`, scalar coefficient `2 * r ^ 3`, and metric and
scalar curvature at physical time `T - (r * s) ^ 2`. -/
public theorem regularizedReducedAction_comp_div (T : ℝ) (α : ℝ → M) (a b : ℝ)
    {r : ℝ} (hr : 0 < r) :
    regularizedReducedAction I g T (fun u ↦ α (u / r)) (r * a) (r * b) =
      ∫ s in a..b,
        (g (T - (r * s) ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) /
          (2 * r) + 2 * r ^ 3 * s ^ 2 * (g (T - (r * s) ^ 2)).scalarCurvature (α s) := by
  rw [regularizedReducedAction_def, ← intervalIntegral.smul_integral_comp_mul_left,
    smul_eq_mul, ← intervalIntegral.integral_const_mul]
  simp_rw [mul_regularizedReducedActionDensity_comp_div T α hr]

/-- Integrability of a dilated density can be checked on the original undilated interval. -/
public theorem intervalIntegrable_regularizedReducedActionDensity_comp_div_iff
    (T : ℝ) (α : ℝ → M) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (regularizedReducedActionDensity g T (fun u ↦ α (u / r)))
        volume (r * a) (r * b) ↔
      IntervalIntegrable (fun s ↦
        (g (T - (r * s) ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) /
          (2 * r) + 2 * r ^ 3 * s ^ 2 * (g (T - (r * s) ^ 2)).scalarCurvature (α s))
        volume a b := by
  let f := regularizedReducedActionDensity g T (fun u ↦ α (u / r))
  have h := IntervalIntegrable.comp_mul_left_iff (f := f) (a := r * a) (b := r * b) hr.ne'
  rw [mul_div_cancel_left₀ a hr.ne', mul_div_cancel_left₀ b hr.ne'] at h
  simp_rw [← mul_regularizedReducedActionDensity_comp_div T α hr]
  -- Name the dilated density on both intervals to apply the integrability change of variables.
  change IntervalIntegrable f volume (r * a) (r * b) ↔
    IntervalIntegrable (fun s ↦ r * f (r * s)) volume a b
  rw [← h]
  refine ⟨fun h' ↦ h'.const_mul _, fun h' ↦ ?_⟩
  simpa only [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] using h'.const_mul r⁻¹

end TauCeti.Manifold
