/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes.Triangle
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.CurveIntegral

/-!
# Stokes' theorem for path integrals on a triangle

The exterior derivative integral on a positively oriented planar triangle equals
the oriented sum of manifold path integrals along its affine sides.
-/

public section

open Complex Set MeasureTheory
open scoped Manifold

namespace TauCeti.Green

/-- Stokes' theorem for manifold path integrals along the affine sides of a positively
oriented planar triangle. -/
theorem pathIntegral_boundary_triangle {a b c : ℂ} (hdet : 0 < triangleDet a b c)
    {U : Set ℂ} (hU : IsOpen U) (hTU : convexHull ℝ {a, b, c} ⊆ U)
    {ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hω : ContDiffOn ℝ 1 ω U) :
    pathIntegral (I := 𝓘(ℝ, ℂ)) ω (AffineMap.lineMap a b) 0 1 +
      pathIntegral (I := 𝓘(ℝ, ℂ)) ω (AffineMap.lineMap b c) 0 1 -
      pathIntegral (I := 𝓘(ℝ, ℂ)) ω (AffineMap.lineMap a c) 0 1 =
      ∫ z in convexHull ℝ {a, b, c}, extDeriv ω z ![1, I] := by
  let φ : RoughForm 𝓘(ℝ, ℂ) ℂ ℝ 1 := ω
  -- Read the same flat coefficient function as a rough form for the path comparison.
  change pathIntegral φ (AffineMap.lineMap a b) 0 1 +
    pathIntegral φ (AffineMap.lineMap b c) 0 1 -
    pathIntegral φ (AffineMap.lineMap a c) 0 1 = _
  rw [pathIntegral_lineMap_eq_curveIntegral, pathIntegral_lineMap_eq_curveIntegral,
    pathIntegral_lineMap_eq_curveIntegral]
  exact integral_extDeriv_triangle hdet hU hTU hω

end TauCeti.Green
