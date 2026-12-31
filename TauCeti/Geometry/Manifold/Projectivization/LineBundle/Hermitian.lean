/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian.FromReal
public import TauCeti.Topology.VectorBundle.Riemannian.Existence
public import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# A compatible metric on the native hyperplane bundle of CP²

The native bundle is `twistCore (n := 2) 1`, with its original atlas and total-space topology.
A continuous real metric supplies compatible Hermitian fibre data. The coordinate norm alone
is not assumed to be continuous on the bundle total space.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped LinearAlgebra.Projectivization

namespace Projectivization

-- These coordinate data are used only to construct the compatible metric below.
-- Their fibre norm is not assumed continuous on the native bundle total space.
/-- The norm of `ℂ` on each fibre of the hyperplane bundle, used only to build the metric below. -/
local instance hyperplaneCoordinateNorm (x : ℙ ℂ (Fin 3 → ℂ)) :
    NormedAddCommGroup ((twistCore (𝕜 := ℂ) (n := 2) 1).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

/-- The complex normed-space structure of `ℂ` on each fibre of the hyperplane bundle. -/
local instance hyperplaneCoordinateComplexSpace (x : ℙ ℂ (Fin 3 → ℂ)) :
    NormedSpace ℂ ((twistCore (𝕜 := ℂ) (n := 2) 1).Fiber x) :=
  inferInstanceAs (NormedSpace ℂ ℂ)

/-- The real normed-space structure of `ℂ` on each fibre of the hyperplane bundle. -/
local instance hyperplaneCoordinateRealSpace (x : ℙ ℂ (Fin 3 → ℂ)) :
    NormedSpace ℝ ((twistCore (𝕜 := ℂ) (n := 2) 1).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ ℂ)

/-- The fibres of the hyperplane bundle carry the scalar tower `ℝ`, `ℂ` of `ℂ`. -/
local instance hyperplaneCoordinateScalarTower (x : ℙ ℂ (Fin 3 → ℂ)) :
    IsScalarTower ℝ ℂ ((twistCore (𝕜 := ℂ) (n := 2) 1).Fiber x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)

/-- The hyperplane bundle as a real vector bundle, by restriction of scalars. -/
local instance hyperplaneRealVectorBundle :
    VectorBundle ℝ ℂ (twistCore (𝕜 := ℂ) (n := 2) 1).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- A continuous real metric on the native hyperplane bundle of complex projective two-space. -/
def hyperplaneRealMetricCP2 :
    ContinuousRiemannianMetric ℂ (twistCore (𝕜 := ℂ) (n := 2) 1).Fiber :=
  Classical.choice (nonempty_continuousRiemannianMetric
    (F := ℂ) (E := (twistCore (𝕜 := ℂ) (n := 2) 1).Fiber))

/-- Compatible Hermitian norm data on a native hyperplane fibre, retaining its topology. -/
@[expose, instance_reducible] def hyperplaneHermitianNormCP2 (x : ℙ ℂ (Fin 3 → ℂ)) :
    NormedAddCommGroup ((twistCore (𝕜 := ℂ) (n := 2) 1).Fiber x) :=
  hermitianNormFromRealMetric hyperplaneRealMetricCP2 x

/-- Compatible Hermitian inner product data on the same native hyperplane fibre. -/
@[expose, instance_reducible] def hyperplaneHermitianInnerCP2 (x : ℙ ℂ (Fin 3 → ℂ)) :
    letI := hyperplaneHermitianNormCP2 x
    InnerProductSpace ℂ ((twistCore (𝕜 := ℂ) (n := 2) 1).Fiber x) :=
  hermitianInnerFromRealMetric hyperplaneRealMetricCP2 x

/-- The compatible fibre norm is continuous on the original native hyperplane total space. -/
theorem continuousFiberNorm_hyperplaneHermitianCP2 :
    letI : ∀ x, NormedAddCommGroup ((twistCore (𝕜 := ℂ) (n := 2) 1).Fiber x) :=
      hyperplaneHermitianNormCP2
    ContinuousFiberNorm ℂ (twistCore (𝕜 := ℂ) (n := 2) 1).Fiber :=
  continuousFiberNorm_hermitianFromRealMetric hyperplaneRealMetricCP2

/-- The compatible Hermitian norm induces literally the native hyperplane fibre topology. -/
theorem hyperplaneHermitianNormCP2_topology (x : ℙ ℂ (Fin 3 → ℂ)) :
    @UniformSpace.toTopologicalSpace ((twistCore (𝕜 := ℂ) (n := 2) 1).Fiber x)
      (hyperplaneHermitianNormCP2 x).toPseudoMetricSpace.toUniformSpace =
        (twistCore (𝕜 := ℂ) (n := 2) 1).topologicalSpaceFiber x := by
  rfl

end Projectivization
