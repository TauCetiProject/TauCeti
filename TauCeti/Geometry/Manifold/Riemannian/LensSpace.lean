/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.LensSpace
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Quotient

/-!
# Round metrics on weighted lens spaces

The metric descends to the smooth orbit atlas on `TauCeti.LensSpace`. The finite
rotation group acts by ambient linear isometries, so its tangent maps preserve
the round inner product. The projection is a local Riemannian isometry.
For all unit weights the quotient has curvature tensor of parameter one and
scalar curvature `(2k + 1) 2k`. In particular, both `L(5, 1)` and `L(5, 2)`
have scalar curvature six. In dimension one the scalar curvature vanishes.
-/

public section

open Bundle Metric
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.LensSpace

variable (m : ℕ) [NeZero m] {k : ℕ} (a : Fin (k + 1) → (ZMod m)ˣ)

local notation "V" => EuclideanSpace ℂ (Fin (k + 1))
local notation "I" => 𝓡 (2 * k + 1)

/-- The weighted rotation acts by isometries on the tangent spaces of the unit sphere. -/
theorem inner_mfderiv_lensGroup (g : lensGroup m a)
    (x : sphere (0 : V) 1) (u v : TangentSpace I x) :
    inner ℝ (mfderiv I I (g • ·) x u) (mfderiv I I (g • ·) x v) = inner ℝ u v :=
  (g.val.isLocalRiemannianIsometry_unitSphereEquiv
    (n := 2 * k + 1) (k := 2 * k + 1)).inner_mfderiv x u v

/-- The descended metric on the weighted lens space of real dimension `2k + 1`. -/
def roundMetric :
    ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin (2 * k + 1)))
      (fun x : LensSpace m a ↦ TangentSpace I x) :=
  sphereRoundQuotientMetric (inner_mfderiv_lensGroup m a)

/-- The orbit projection to the lens space with its round metric is locally isometric. -/
theorem isLocalRiemannianIsometry_mk :
    letI : RiemannianBundle (fun x : LensSpace m a ↦ TangentSpace I x) :=
      ⟨(roundMetric m a).toRiemannianMetric⟩
    IsLocalRiemannianIsometry I I (mk m a) := by
  rw [mk_def]
  exact isLocalRiemannianIsometry_quotientMk_sphereRoundQuotientMetric
    (inner_mfderiv_lensGroup m a)

/-- The curvature tensor of the quotient metric has parameter one. -/
theorem isConstantCurvatureTensor_roundMetric : (roundMetric m a).IsConstantCurvatureTensor 1 :=
  isConstantCurvatureTensor_sphereRoundQuotientMetric (inner_mfderiv_lensGroup m a)

/-- All choices of unit weights give the same scalar curvature. -/
@[simp]
theorem scalarCurvature_roundMetric (x : LensSpace m a) :
    (roundMetric m a).scalarCurvature x = (2 * (k : ℝ) + 1) * (2 * k) := by
  refine (scalarCurvature_sphereRoundQuotientMetric (inner_mfderiv_lensGroup m a) x).trans ?_
  simp

/-- The round lens metric has positive scalar curvature exactly in dimensions at least three. -/
@[simp]
theorem hasPositiveScalarCurvature_roundMetric_iff :
    (roundMetric m a).HasPositiveScalarCurvature ↔ 1 ≤ k := by
  rw [ContMDiffRiemannianMetric.hasPositiveScalarCurvature_iff]
  constructor
  · intro h
    by_contra! hk
    have hk' : k = 0 := by omega
    simpa [hk'] using h (Classical.arbitrary _)
  · intro hk x
    rw [scalarCurvature_roundMetric]
    change 0 < k at hk
    positivity

end TauCeti.LensSpace

end
