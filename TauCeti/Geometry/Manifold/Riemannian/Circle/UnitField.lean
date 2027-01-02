/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Positive unit field of the round circle

The increasing angular field, divided by the positive radius, is a smooth unit field
in the radius-scaled metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 19.12.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions),
  [`Circle/Frame.lean`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/RicciFlow/Product/Circle/Frame.lean).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold TauCeti.RoundCircle

namespace TauCeti.Manifold

/-- The increasing angular field scaled by `r⁻¹`. For positive `r` it has unit norm in
the round metric of radius `r`. -/
def roundCircleUnitField (r : ℝ) (z : Metric.sphere (0 : ℂ) 1) : TangentSpace (𝓡 1) z :=
  ((r⁻¹ : ℝ) • TauCeti.circleRotationField) z

/-- The round unit field is the rotation field scaled by the reciprocal radius. -/
theorem roundCircleUnitField_eq_smul_circleRotationField (r : ℝ) :
    roundCircleUnitField r = ⇑((r⁻¹ : ℝ) • TauCeti.circleRotationField) := by
  unfold roundCircleUnitField
  rfl

/-- The radius-normalized angular field is smooth. -/
theorem contMDiff_roundCircleUnitField (r : ℝ) :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞ (T% (roundCircleUnitField r)) := by
  rw [roundCircleUnitField_eq_smul_circleRotationField]
  exact ((r⁻¹ : ℝ) • TauCeti.circleRotationField).contMDiff

/-- At angle `x`, the field is the increasing angular velocity divided by the radius. -/
@[simp]
theorem roundCircleUnitField_exp (r x : ℝ) :
    roundCircleUnitField r (Circle.exp x) = r⁻¹ • curveVelocity (𝓡 1) Circle.exp x := by
  let e : ℝ → Metric.sphere (0 : ℂ) 1 := Circle.exp
  -- Fix the sphere codomain so the section and angular velocity use the same tangent fiber.
  change roundCircleUnitField r (e x) = r⁻¹ • curveVelocity (𝓡 1) e x
  have hangular : curveVelocity (𝓡 1) e x = TauCeti.circleRotationField (e x) :=
    TauCeti.curveVelocity_circleExp x
  exact (congrFun (ContMDiffSection.coe_smul (r⁻¹ : ℝ) TauCeti.circleRotationField) (e x)).trans
    (congrArg ((r⁻¹ : ℝ) • ·) hangular.symm)

/-- The angular field has norm one in the round metric of positive radius `r`. -/
@[simp]
theorem norm_roundCircleUnitField {r : ℝ} (hr : 0 < r) (z : Metric.sphere (0 : ℂ) 1) :
    letI : RiemannianBundle (TangentSpace (𝓡 1) : Metric.sphere (0 : ℂ) 1 → Type _) :=
      ⟨(TauCeti.sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).toRiemannianMetric⟩
    ‖roundCircleUnitField r z‖ = 1 := by
  let g := TauCeti.sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr
  let : RiemannianBundle (TangentSpace (𝓡 1) : Metric.sphere (0 : ℂ) 1 → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  let e : ℝ → Metric.sphere (0 : ℂ) 1 := Circle.exp
  have he : roundCircleUnitField r (e x) = (r⁻¹ : ℝ) • curveVelocity (𝓡 1) e x :=
    roundCircleUnitField_exp r x
  have hinner : g.inner (e x) (curveVelocity (𝓡 1) e x) (curveVelocity (𝓡 1) e x) = r ^ 2 :=
    TauCeti.sphereRoundMetricOfRadius_inner_curveVelocity_circleExp hr x
  have hs := g.norm_sq (e x) (curveVelocity (𝓡 1) e x)
  rw [hinner] at hs
  have hn : ‖curveVelocity (𝓡 1) e x‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hs
  calc
    ‖roundCircleUnitField r (e x)‖ = ‖(r⁻¹ : ℝ) • curveVelocity (𝓡 1) e x‖ := congrArg norm he
    _ = 1 := by
      rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']

end TauCeti.Manifold
