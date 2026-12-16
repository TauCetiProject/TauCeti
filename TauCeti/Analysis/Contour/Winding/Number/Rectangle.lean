/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Green.Polygonal.Geometry
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Analysis.Contour.Winding.Number.Segment.Bounds
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.StarConvex

/-!
# Winding numbers of the boundary of a rectangle

This file evaluates the generalized winding number `TauCeti.Contour.windingNumber` of the closed
rectangle boundary `Complex.rectBoundary z w` on `[0, 4]`:

* about a point of the open rectangle `Ioo z.re w.re ×ℂ Ioo z.im w.im` it is `1`
  (`TauCeti.Contour.windingNumber_rectBoundary_eq_one`). The hypothesis forces `z` to be the lower
  left corner, so the boundary is traversed counterclockwise;
* about a point outside the closed rectangle `Complex.Rectangle z w` it is `0`
  (`TauCeti.Contour.windingNumber_rectBoundary_eq_zero`), whatever the position of the corners.

Consequently the boundary is null-homologous in every set containing the closed rectangle
(`TauCeti.Contour.isNullHomologous_rectBoundary`). These are the inputs that let the argument
principle and the residue theorem for null-homologous curves count the zeros and poles of a
function inside a rectangle, as in the Riemann–von Mangoldt formula.

The interior value holds because an interior point lies strictly to the left of each of the four
edges, so the quadrilateral winds once around it
(`Polygon.windingNumber_contourCycle_eq_one_of_forall_triangleDet_pos`).
The exterior value holds because the rectangle is convex, so the curve contracts inside it.
-/

public section

open Set Complex

namespace TauCeti.Contour

variable {z w p : ℂ}

/-- **The winding number of a rectangle boundary vanishes outside the closed rectangle.** -/
theorem windingNumber_rectBoundary_eq_zero (hp : p ∉ Rectangle z w) :
    windingNumber (rectBoundary z w) 0 4 p = 0 :=
  AbsolutelyContinuousOnInterval.windingNumber_eq_zero_of_starConvex
    (isPiecewiseC1On_rectBoundary z w).absolutelyContinuousOnInterval
    ((convex_rectangle z w).starConvex (rectBoundary_mem_rectangle 0)) (by simp)
    (fun t _ ↦ rectBoundary_mem_rectangle t) hp

/-- **The boundary of a rectangle is null-homologous in every set containing the rectangle.** -/
theorem isNullHomologous_rectBoundary {U : Set ℂ} (hU : Rectangle z w ⊆ U) :
    IsNullHomologous (rectBoundary z w) 0 4 U :=
  ((isPiecewiseC1On_rectBoundary z w).absolutelyContinuousOnInterval.isNullHomologous_of_starConvex
    ((convex_rectangle z w).starConvex (rectBoundary_mem_rectangle 0)) (by simp)
    (fun t _ ↦ rectBoundary_mem_rectangle t)).mono hU

/-- **The boundary of a rectangle winds once around every point of the open rectangle.** The
hypothesis forces `z` to be the lower left corner, so that the boundary is traversed
counterclockwise. -/
theorem windingNumber_rectBoundary_eq_one (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    windingNumber (rectBoundary z w) 0 4 p = 1 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp
  -- Each edge sees `p` strictly on its left.
  have h := (rectPolygon z w).windingNumber_contourCycle_eq_one_of_forall_triangleDet_pos
    (z := p) fun i ↦ by fin_cases i <;> simp [Green.triangleDet_def, finRotate_apply] <;> nlinarith
  rwa [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
    Nat.cast_ofNat, ← rectBoundary_def] at h

end TauCeti.Contour
