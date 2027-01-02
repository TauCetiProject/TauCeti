/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
import TauCeti.Analysis.Normed.Affine.Collinear
import TauCeti.Geometry.Euclidean.IntegralGeometry.CauchyPerimeter

/-!
# Mean width and perimeter of triangles and quadrilaterals

Let `E` be a real inner product space of finite dimension `d`, and let
`m_d = TauCeti.Probability.sphereAbsMean d` be the average of `|⟪e, u⟫|` over the unit sphere for a
unit vector `e`. In every direction the width of a triangle is half the sum of the widths of its
sides, and the same holds for a quadrilateral whose diagonals meet. Averaging over the directions,
the mean width of such a polygon is `m_d / 2` times the sum of its side lengths
(`Set.meanWidth_triple`, `Set.meanWidth_quadrilateral`).

In the plane `m₂ = 2 / π`, so Cauchy's perimeter formula gives the expected length of the boundary:
the sum of the side lengths (`TauCeti.euclideanHausdorffMeasure_frontier_convexHull_triple`,
`TauCeti.euclideanHausdorffMeasure_frontier_convexHull_quadrilateral`).

## Main statements

* `Set.meanWidth_triple`, `Set.meanWidth_quadrilateral`: the mean width of a triangle, and of a
  quadrilateral whose diagonals meet, in any dimension.
* `TauCeti.euclideanHausdorffMeasure_frontier_convexHull_triple`,
  `TauCeti.euclideanHausdorffMeasure_frontier_convexHull_quadrilateral`: the length of the boundary
  of a triangle and of a convex quadrilateral in the plane is the sum of the side lengths.
-/

public section

open Bornology MeasureTheory Module Set TauCeti.Probability
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

namespace Set

variable [FiniteDimensional ℝ E]

/-- **The mean width of a convex quadrilateral.** If the diagonals `[a, c]` and `[b, d]` meet, the
mean width of `{a, b, c, d}`, hence of its convex hull, is `m_d / 2` times the sum of the four side
lengths, where `m_d = sphereAbsMean (finrank ℝ E)`. -/
theorem meanWidth_quadrilateral {a b c d : E}
    (h : (segment ℝ a c ∩ segment ℝ b d).Nonempty) :
    meanWidth {a, b, c, d} =
      sphereAbsMean (finrank ℝ E) / 2 * (dist a b + dist b c + dist c d + dist d a) := by
  have hint := integral_sum_mul_abs_inner_uniformSphereMeasure Finset.univ
    ![a - b, b - c, c - d, d - a] fun _ ↦ 1
  simp only [Fin.sum_univ_four, Matrix.cons_val, one_mul] at hint
  simp only [meanWidth_def, widthFunction_quadrilateral h, integral_div, hint, dist_eq_norm]
  ring

/-- **The mean width of a triangle.** The mean width of `{a, b, c}`, hence of its convex hull, is
`m_d / 2` times the sum of the side lengths, where `m_d = sphereAbsMean (finrank ℝ E)`. -/
theorem meanWidth_triple (a b c : E) :
    meanWidth {a, b, c} =
      sphereAbsMean (finrank ℝ E) / 2 * (dist a b + dist b c + dist c a) := by
  simpa using meanWidth_quadrilateral (a := a) (b := b) (c := c) (d := c)
    ⟨c, right_mem_segment ℝ a c, right_mem_segment ℝ b c⟩

end Set

namespace TauCeti

/-- **The perimeter of a convex quadrilateral.** In a two-dimensional real inner product space, let
`a, b, c, d` be points that do not all lie on a line and whose diagonals `[a, c]` and `[b, d]` meet.
The length of the boundary of their convex hull is the sum of the four side lengths. -/
theorem euclideanHausdorffMeasure_frontier_convexHull_quadrilateral (hE : finrank ℝ E = 2)
    {a b c d : E} (h : (segment ℝ a c ∩ segment ℝ b d).Nonempty)
    (hcol : ¬Collinear ℝ {a, b, c, d}) :
    μHE[1] (frontier (convexHull ℝ {a, b, c, d})) =
      ENNReal.ofReal (dist a b + dist b c + dist c d + dist d a) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hK : Convex ℝ (convexHull ℝ {a, b, c, d}) := convex_convexHull ℝ _
  rw [hK.euclideanHausdorffMeasure_frontier hE (isBounded_convexHull.2 (toFinite _).isBounded)
      ((hK.interior_nonempty_iff_not_collinear hE).2 <| mt (.subset (subset_convexHull ℝ _)) hcol),
    meanWidth_convexHull, meanWidth_quadrilateral h, hE, sphereAbsMean_two]
  congr 1
  field_simp

/-- **The perimeter of a triangle.** In a two-dimensional real inner product space, the length of
the boundary of the triangle with vertices `a, b, c` not on a line is the sum of its side
lengths. -/
theorem euclideanHausdorffMeasure_frontier_convexHull_triple (hE : finrank ℝ E = 2) {a b c : E}
    (hcol : ¬Collinear ℝ {a, b, c}) :
    μHE[1] (frontier (convexHull ℝ {a, b, c})) =
      ENNReal.ofReal (dist a b + dist b c + dist c a) := by
  simpa using euclideanHausdorffMeasure_frontier_convexHull_quadrilateral hE
    (a := a) (b := b) (c := c) (d := c)
    ⟨c, right_mem_segment ℝ a c, right_mem_segment ℝ b c⟩ (by simpa using hcol)

end TauCeti
