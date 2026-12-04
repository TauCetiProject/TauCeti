/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Corner contractions of the Sierpiński gasket

`sierpinskiCorner` gives the three vertices of a unit equilateral triangle in the Euclidean
plane. The maps `sierpinskiMap` take midpoints with these vertices; `sierpinskiMap_lipschitz`
uses Mathlib’s midpoint distance bound to show that they are half-scale contractions, and
`sierpinskiMap_fixedPoint` identifies their fixed corners.
-/

public section

noncomputable section

namespace TauCeti

/-- The three corners `(0, 0)`, `(1, 0)`, and `(1 / 2, √3 / 2)` of the unit equilateral
triangle, in that order. -/
def sierpinskiCorner : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]]

/-- The coordinates of `sierpinskiCorner i` are the `i`-th entry of the vertex list. -/
@[simp]
theorem sierpinskiCorner_apply (i : Fin 3) :
    sierpinskiCorner i =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]] i := by
  rw [sierpinskiCorner]

/-- The map towards `sierpinskiCorner i` sends `x` to the midpoint of that corner and `x`. -/
def sierpinskiMap (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ (sierpinskiCorner i) x

/-- Applying `sierpinskiMap i` takes the midpoint with `sierpinskiCorner i`. -/
@[simp]
theorem sierpinskiMap_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiMap i x = midpoint ℝ (sierpinskiCorner i) x := by
  rw [sierpinskiMap]

/-- Each `sierpinskiMap i` is Lipschitz with constant `1 / 2`. -/
theorem sierpinskiMap_lipschitz (i : Fin 3) : LipschitzWith (1 / 2) (sierpinskiMap i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h : dist (sierpinskiMap i x) (sierpinskiMap i y) ≤
      (dist (sierpinskiCorner i) (sierpinskiCorner i) + dist x y) / 2 := by
    rw [sierpinskiMap_apply, sierpinskiMap_apply]
    exact dist_midpoint_midpoint_le (sierpinskiCorner i) x (sierpinskiCorner i) y
  simpa only [dist_self, zero_add, div_eq_mul_inv, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_ofNat, one_mul, mul_comm] using h

/-- The corner `sierpinskiCorner i` is fixed by its corresponding map `sierpinskiMap i`. -/
theorem sierpinskiMap_fixedPoint (i : Fin 3) :
    sierpinskiMap i (sierpinskiCorner i) = sierpinskiCorner i := by
  rw [sierpinskiMap_apply, midpoint_self]

end TauCeti
