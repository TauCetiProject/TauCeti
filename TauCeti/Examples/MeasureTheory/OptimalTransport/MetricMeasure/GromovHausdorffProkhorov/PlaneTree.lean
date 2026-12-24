/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.PlaneTree

/-!
# Small plane trees compared with the trees coded by their contours

A tree with one vertex and the tree coded by its contour are both points, at distance `0`. The tree
with two vertices, with edges of length `1`, has two points, whose images in the tree coded by its
contour are at distance `1`, and the two spaces are at Gromov–Hausdorff–Prokhorov distance at most
`2`. For any plane trees, the distance tends to `0` with the length of the edges.
-/

public section

namespace TauCeti.Examples.GromovHausdorffProkhorov

open Filter MeasureTheory PlaneTree ScaledTree Topology

/-- The tree with one vertex is at distance `0` from the tree coded by its contour, whatever the
edge length. -/
example (a : ℝ) :
    ghpDist (uniformVertex (leaf ()) a : Measure (ScaledTree (leaf ()) a))
      (CodedTree.mass (a • (leaf ()).contourFunction) :
        Measure (CodedTree (a • (leaf ()).contourFunction))) = 0 := by
  have : Subsingleton (CodedTree (a • (leaf ()).contourFunction)) := by
    rw [contourFunction_leaf, smul_zero]
    infer_instance
  rw [ghpDist_def, ghpEDist_eq_zero_of_subsingleton (by rw [measure_univ, measure_univ]),
    ENNReal.toReal_zero]

/-- The tree with two vertices. -/
def edge : PlaneTree Unit := node () [leaf ()]

/-- The images of the two vertices of `edge` are at distance `1`, and the two spaces are at distance
at most `2`. -/
example : dist (CodedTree.root ((1 : ℝ) • edge.contourFunction))
      (toCodedTree edge zero_le_one (vertex edge 1 ⟨[1], by simp [edge]⟩)) = 1 ∧
    ghpDist (uniformVertex edge 1 : Measure (ScaledTree edge 1))
      (CodedTree.mass ((1 : ℝ) • edge.contourFunction) :
        Measure (CodedTree ((1 : ℝ) • edge.contourFunction))) ≤ 2 := by
  refine ⟨?_, (ghpDist_scaledTree_codedTree_le edge zero_le_one).trans_eq (mul_one 2)⟩
  rw [← toCodedTree_root edge zero_le_one, (isometry_toCodedTree edge zero_le_one).dist_eq]
  simp

/-- When the edge lengths tend to `0`, plane trees of any sizes and the trees coded by their
contours become close. -/
example (t : ℕ → PlaneTree Unit) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (h : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n ↦ ghpDist
      (uniformVertex (t n) (a n) : Measure (ScaledTree (t n) (a n)))
      (CodedTree.mass (a n • (t n).contourFunction) :
        Measure (CodedTree (a n • (t n).contourFunction)))) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ by rw [ghpDist_def]; exact ENNReal.toReal_nonneg)
    (fun n ↦ ghpDist_scaledTree_codedTree_le (t n) (ha n)) (by simpa using h.const_mul 2)

end TauCeti.Examples.GromovHausdorffProkhorov
