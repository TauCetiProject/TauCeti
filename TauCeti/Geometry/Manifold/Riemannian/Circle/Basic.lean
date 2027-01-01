/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius.Basic
public import TauCeti.Geometry.Sphere.LinearIsometry

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# The round metric on the unit circle

The complex unit circle is the unit sphere in the real inner-product space `ℂ`. This file names
its induced round metric and records its ambient-coordinate inner product formula.

The construction reuses `TauCeti.sphereRoundMetric`; the circle is definitionally the unit sphere
of `ℂ`, so no second metric or auxiliary identification is introduced.

Open the scope `TauCeti.RoundCircle` to use this metric with its sphere chart, continuity and
smoothness instances.
`Circle.roundMetricCircle_inner` computes the metric in ambient coordinates;
`TauCeti.roundMetricCircleSmooth` is the same metric as a smooth Riemannian metric, for
constructions such as descent to quotients; rotations preserve it
(`TauCeti.roundMetricCircleSmooth_inner_mfderiv_mul_left`), being restrictions of the linear
isometries `rotation a` of `ℂ` (`Circle.coe_unitSphereEquiv_rotation`).
`TauCeti.norm_curveVelocity_circleExp` gives unit speed by specializing
`TauCeti.norm_curveVelocity_sphereGreatCircle`. The radius-scaled round metric gives the
angular velocity squared norm `r²`.
-/

public section

open Bundle
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

scoped[TauCeti.RoundCircle] attribute [instance] finrank_real_complex_fact'

namespace RoundCircle

/-- The sphere chart structure made available through Circle's opaque type abbreviation. -/
noncomputable scoped instance circleChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

end RoundCircle

open scoped TauCeti.RoundCircle

/-- The Riemannian bundle carrying the induced round metric on the complex unit circle.

Its body is exposed so that, as for the sphere chart above, results about the round unit sphere
of `ℂ` apply to `Circle` by unfolding. -/
@[expose, instance_reducible]
noncomputable def roundMetricCircle :
    RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  ⟨(sphereRoundMetric (E := ℂ) (n := 1)).toRiemannianMetric⟩

scoped[TauCeti.RoundCircle] attribute [instance] roundMetricCircle

namespace RoundCircle

/-- The round metric on the circle is continuous, as is the round metric on the sphere. -/
noncomputable scoped instance instIsContinuousRiemannianBundleCircle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  (inferInstance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
    (fun z : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) z))

/-- The round metric on the circle is analytic, as is the round metric on the sphere. -/
noncomputable scoped instance instIsContMDiffRiemannianBundleCircle :
    IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  (inferInstance : IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
    (fun z : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) z))

end RoundCircle

open scoped TauCeti.RoundCircle

/-- The angular parametrization of the round circle has unit speed. -/
@[simp]
theorem norm_curveVelocity_circleExp (t : ℝ) : ‖Manifold.curveVelocity (𝓡 1) Circle.exp t‖ = 1 := by
  let p : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  let q : Metric.sphere (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  have hpq : inner ℝ (p : ℂ) (q : ℂ) = 0 := by simp [p, q]
  have hexp : sphereGreatCircle p q hpq = (Circle.exp : ℝ → Circle) := by
    funext r
    apply Subtype.ext
    simp only [coe_sphereGreatCircle, p, q, Circle.coe_exp, Complex.real_smul,
      mul_one, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h := norm_curveVelocity_sphereGreatCircle (n := 1) p q hpq t
  rw [hexp] at h
  exact h

namespace Manifold

/-- The radius-scaled metric, written on `Circle` with its usual manifold structure. -/
noncomputable abbrev roundCircleMetricOfRadius {r : ℝ} (hr : 0 < r) :
    ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1) : Circle → Type _) :=
  sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr

end Manifold

/-- In the radius-scaled round metric, the angular velocity has squared norm `r²`. -/
theorem sphereRoundMetricOfRadius_inner_curveVelocity_circleExp {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).inner (Circle.exp t)
      (Manifold.curveVelocity (𝓡 1) Circle.exp t)
      (Manifold.curveVelocity (𝓡 1) Circle.exp t) = r ^ 2 := by
  let v := Manifold.curveVelocity (𝓡 1) Circle.exp t
  calc
    _ = r ^ 2 * inner ℝ v v :=
      sphereRoundMetricOfRadius_inner (E := ℂ) (n := 1) hr (Circle.exp t) v v
    _ = r ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      simp only [v, norm_curveVelocity_circleExp, one_pow, mul_one]

end TauCeti

open scoped TauCeti.RoundCircle

namespace Circle

/-- The round metric pairs circle tangent vectors by the ambient complex inner product of their
manifold derivatives under the inclusion into `ℂ`. -/
@[simp]
theorem roundMetricCircle_inner (x : Circle) (v w : TangentSpace (𝓡 1) x) :
    inner ℝ v w =
      inner ℝ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x v)
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x w) := by
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply,
    mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, NormedSpace.fromTangentSpace_symm_apply]
  exact TauCeti.inner_tangentSpace_sphere (E := ℂ) (n := 1) x v w

/-- Left multiplication by `a` on the unit circle is the restriction of the rotation `rotation a`
of `ℂ` to the unit sphere. -/
theorem coe_unitSphereEquiv_rotation (a : Circle) :
    ⇑(LinearIsometryEquiv.unitSphereEquiv (rotation a)) = (a * ·) :=
  funext fun z ↦ Subtype.ext ((LinearIsometryEquiv.coe_unitSphereEquiv_apply _ z).trans
    (rotation_apply a z))

end Circle

namespace TauCeti

/-- The round metric of the unit circle, as a smooth Riemannian metric
(`TauCeti.roundMetricCircleSmooth_inner`). -/
noncomputable def roundMetricCircleSmooth :
    ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  (sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top

/-- The smooth round metric has the inner products of `TauCeti.roundMetricCircle`. -/
@[simp]
theorem roundMetricCircleSmooth_inner (x : Circle) (v w : TangentSpace (𝓡 1) x) :
    roundMetricCircleSmooth.inner x v w = ⟪v, w⟫_ℝ := by
  rw [Circle.roundMetricCircle_inner, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply,
    mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, NormedSpace.fromTangentSpace_symm_apply,
    roundMetricCircleSmooth,
    ContMDiffRiemannianMetric.ofLE_inner]
  exact sphereRoundMetric_inner (E := ℂ) (n := 1) x v w

/-- **Rotations are isometries of the round circle**: left multiplication by `a` preserves the
smooth round metric, as the restriction of the linear isometry `rotation a` of `ℂ`. -/
theorem roundMetricCircleSmooth_inner_mfderiv_mul_left (a x : Circle)
    (v w : TangentSpace (𝓡 1) x) :
    roundMetricCircleSmooth.inner (a * x) (mfderiv (𝓡 1) (𝓡 1) (a * ·) x v)
        (mfderiv (𝓡 1) (𝓡 1) (a * ·) x w) =
      roundMetricCircleSmooth.inner x v w := by
  have h := (LinearIsometryEquiv.unitSphereRiemannianIsometry (n := 1) (k := 1)
    (rotation a)).inner_mfderiv x v w
  rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry,
    Circle.coe_unitSphereEquiv_rotation] at h
  rw [roundMetricCircleSmooth_inner, roundMetricCircleSmooth_inner]
  exact h

end TauCeti
