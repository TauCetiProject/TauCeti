/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Constant rescaling of the curvature operator

On the fixed exterior square of the tangent space, the curvature bilinear form scales by
`c` under the metric change `g ↦ c g`, whereas the exterior-square inner product scales by
`c²`. Consequently the lower bound of the curvature operator scales by `c⁻¹`, and
nonnegativity is preserved and reflected.

## References

* J. W. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 4.26.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- Constant metric scaling multiplies the curvature form on fixed bivectors by the scale. -/
theorem curvatureOperatorForm_rescale_const {c : ℝ} (hc : 0 < c) (x : M) :
    (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).curvatureOperatorForm x =
      c • g.curvatureOperatorForm x := by
  refine exteriorPower.linearMap_ext_ιMulti_two fun u v ↦
    exteriorPower.linearMap_ext_ιMulti_two fun w z ↦ ?_
  simp only [LinearMap.smul_apply, smul_eq_mul, curvatureOperatorForm_ιMulti, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact g.riemannCurvatureTensor_leviCivitaConnection_rescale_const hc x u v z w

omit [T2Space M] in
/-- Constant metric scaling multiplies the exterior-square inner product by the square of the
scale. -/
theorem bivectorInner_rescale_const {c : ℝ} (hc : 0 < c) (x : M) :
    (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).bivectorInner x =
      c ^ 2 • g.bivectorInner x := by
  refine exteriorPower.linearMap_ext_ιMulti_two fun u v ↦
    exteriorPower.linearMap_ext_ιMulti_two fun w z ↦ ?_
  simp only [LinearMap.smul_apply, bivectorInner_ιMulti_two, rescale_inner, smul_eq_mul]
  ring

/-- A lower bound on the curvature operator is divided by the constant metric scaling factor. -/
theorem curvatureOperatorForm_lowerBound_rescale_const_iff {c : ℝ} (hc : 0 < c)
    (x : M) (ν : ℝ) :
    (∀ z, ν / c * (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).bivectorInner x z z ≤
      (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).curvatureOperatorForm x z z) ↔
      ∀ z, ν * g.bivectorInner x z z ≤ g.curvatureOperatorForm x z z := by
  rw [g.curvatureOperatorForm_rescale_const hc, g.bivectorInner_rescale_const hc]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  have hscale : ν / c * c ^ 2 = c * ν := by
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hc.ne', mul_comm]
  refine forall_congr' fun z ↦ ?_
  rw [← mul_assoc, hscale, mul_assoc]
  exact mul_le_mul_iff_of_pos_left hc

/-- Positive constant rescaling preserves and reflects nonnegativity of the curvature
operator. -/
@[simp] theorem hasNonnegativeCurvatureOperatorAt_rescale_const_iff {c : ℝ} (hc : 0 < c) (x : M) :
    (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).HasNonnegativeCurvatureOperatorAt x ↔
      g.HasNonnegativeCurvatureOperatorAt x := by
  simpa only [hasNonnegativeCurvatureOperatorAt_iff_curvatureOperatorForm, zero_div, zero_mul]
    using g.curvatureOperatorForm_lowerBound_rescale_const_iff hc x 0

end Bundle.ContMDiffRiemannianMetric
