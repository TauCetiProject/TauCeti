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

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- Under a square-time dilation, the density times `r` has kinetic coefficient
`1 / (2 * r)` and scalar coefficient `2 * r ^ 3`, with both evaluated at time
`T - (r * s) ^ 2`. Both sides vanish for `r = 0`. -/
public theorem mul_regularizedReducedActionDensity_comp_div (T : ℝ) (α : ℝ → M)
    (r s : ℝ) :
    r * regularizedReducedActionDensity g T (fun u ↦ α (u / r)) (r * s) =
      (g (T - (r * s) ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) /
        (2 * r) + 2 * r ^ 3 * s ^ 2 * (g (T - (r * s) ^ 2)).scalarCurvature (α s) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hpair := (g (T - (r * s) ^ 2)).toRiemannianMetric.inner_curveVelocity_comp_div α r (r * s)
  simp only [ContMDiffRiemannianMetric.toRiemannianMetric_inner] at hpair
  simp only [regularizedReducedActionDensity_def, hpair]
  rw [mul_div_cancel_left₀ s hr]
  field_simp [hr]

/-- Under a square-time dilation, the regularized action is evaluated on the original
interval with kinetic coefficient `1 / (2 * r)`, scalar coefficient `2 * r ^ 3`, and metric and
scalar curvature at physical time `T - (r * s) ^ 2`. The interval integrals are oriented;
the zero dilation gives zero on both sides. -/
public theorem regularizedReducedAction_comp_div (T : ℝ) (α : ℝ → M) (a b r : ℝ) :
    regularizedReducedAction I g T (fun u ↦ α (u / r)) (r * a) (r * b) =
      ∫ s in a..b,
        (g (T - (r * s) ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) /
          (2 * r) + 2 * r ^ 3 * s ^ 2 * (g (T - (r * s) ^ 2)).scalarCurvature (α s) := by
  rw [regularizedReducedAction_def, ← intervalIntegral.smul_integral_comp_mul_left,
    smul_eq_mul, ← intervalIntegral.integral_const_mul]
  simp_rw [mul_regularizedReducedActionDensity_comp_div T α r]

/-- Integrability of a dilated density can be checked on the original undilated interval.
For `r = 0`, the dilated interval is degenerate and the transformed density vanishes. -/
public theorem intervalIntegrable_regularizedReducedActionDensity_comp_div_iff
    (T : ℝ) (α : ℝ → M) (a b r : ℝ) :
    IntervalIntegrable (regularizedReducedActionDensity g T (fun u ↦ α (u / r)))
        volume (r * a) (r * b) ↔
      IntervalIntegrable (fun s ↦
        (g (T - (r * s) ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) /
          (2 * r) + 2 * r ^ 3 * s ^ 2 * (g (T - (r * s) ^ 2)).scalarCurvature (α s))
        volume a b := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  let f := regularizedReducedActionDensity g T (fun u ↦ α (u / r))
  have h := IntervalIntegrable.comp_mul_left_iff (f := f) (a := r * a) (b := r * b) hr
  rw [mul_div_cancel_left₀ a hr, mul_div_cancel_left₀ b hr] at h
  simp_rw [← mul_regularizedReducedActionDensity_comp_div T α r]
  -- Name the dilated density on both intervals to apply the integrability change of variables.
  change IntervalIntegrable f volume (r * a) (r * b) ↔
    IntervalIntegrable (fun s ↦ r * f (r * s)) volume a b
  rw [← h]
  simpa only [smul_eq_mul, hr, false_or] using
    (intervalIntegrable_fun_smul_iff (c := r) (f := fun s ↦ f (r * s))
      (μ := volume) (a := a) (b := b)).symm

end TauCeti.Manifold
