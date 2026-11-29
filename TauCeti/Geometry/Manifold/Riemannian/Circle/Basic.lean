/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The round metric on the unit circle

The complex unit circle is the unit sphere in the real inner-product space `ℂ`. This file names
its induced round metric and records its ambient-coordinate inner product formula.

The construction reuses `TauCeti.sphereRoundMetric`; the circle is definitionally the unit sphere
of `ℂ`, so no second metric or auxiliary identification is introduced.

Open the scope `TauCeti.RoundCircle` to use this metric and its continuity instance.
`Circle.roundMetricCircle_inner` computes the metric in ambient coordinates, and
`TauCeti.norm_curveVelocity_circleExp` gives unit speed by specializing
`TauCeti.norm_curveVelocity_sphereGreatCircle`.
-/

public section

open Bundle
open scoped InnerProductSpace Manifold

local instance circleFinrankFact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by norm_num [Complex.finrank_real_complex]⟩

namespace TauCeti

/-- The sphere chart structure made available through Circle's opaque type abbreviation. -/
noncomputable local instance circleChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

/-- The Riemannian bundle carrying the induced round metric on the complex unit circle. -/
@[instance_reducible]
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
  rw [← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply]
  exact TauCeti.inner_tangentSpace_sphere (E := ℂ) (n := 1) x v w

end Circle
