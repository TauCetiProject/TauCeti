/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Analysis.SierpinskiGasket.Basic

/-!
# Barycentric coordinates with respect to the corners of the Sierpiński gasket

The three corners `p₀ = (0, 0)`, `p₁ = (1, 0)`, `p₂ = (1/2, √3/2)` of the gasket are affinely
independent (`affineIndependent_corner`), so they form an affine basis `cornerBasis` of the plane.
Its coordinates `cornerBasis.coord i` are the barycentric coordinates with respect to the corners:
`cornerBasis.coord i` is `1` at `pᵢ` and `0` at the other two corners
(`coord_cornerBasis_corner`). The cell map `cellMap j`, which takes the midpoint with `pⱼ`, averages
the coordinates of a point with those of `pⱼ` (`coord_cornerBasis_cellMap`).

## Main definitions

* `TauCeti.SierpinskiGasket.cornerBasis`: the corners, as an affine basis of the plane.
-/

public section

noncomputable section

namespace TauCeti.SierpinskiGasket

/-- The three corners of the gasket are affinely independent. -/
theorem affineIndependent_corner : AffineIndependent ℝ corner := by
  rw [show corner = ![corner 0, corner 1, corner 2] from by ext i : 1; fin_cases i <;> rfl,
    affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := corner 0) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv (corner 1) (by simp)
  obtain ⟨s, hs⟩ := hv (corner 2) (by simp)
  have h₁ := congrArg (· 0) hr
  have h₂ := congrArg (· 1) hr
  have h₃ := congrArg (· 1) hs
  simp only [corner_zero, corner_one, corner_two, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.toLp_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at h₁ h₂ h₃
  rcases mul_eq_zero.1 h₂.symm with rfl | h₂
  · simp at h₁
  · simp [h₂] at h₃

/-- The corners of the gasket, as an affine basis of the plane. Its coordinates
`cornerBasis.coord i` are the barycentric coordinates with respect to the corners. -/
def cornerBasis : AffineBasis (Fin 3) ℝ Plane :=
  ⟨corner, affineIndependent_corner,
    affineIndependent_corner.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩

/-- The points of `cornerBasis` are the corners. -/
@[simp]
theorem coe_cornerBasis : ⇑cornerBasis = corner := by
  rfl

/-- The barycentric coordinate `cornerBasis.coord i` is `1` at the corner `pᵢ` and `0` at the
other two. -/
@[simp]
theorem coord_cornerBasis_corner (i j : Fin 3) :
    cornerBasis.coord i (corner j) = if i = j then 1 else 0 := by
  rw [← coe_cornerBasis, AffineBasis.coord_apply]

/-- The cell map `cellMap j` averages each barycentric coordinate with its value at the corner
`pⱼ`. -/
theorem coord_cornerBasis_cellMap (i j : Fin 3) (x : Plane) :
    cornerBasis.coord i (cellMap j x) =
      ((if i = j then 1 else 0) + cornerBasis.coord i x) / 2 := by
  rw [cellMap_apply, AffineMap.map_midpoint, midpoint_eq_smul_add, coord_cornerBasis_corner,
    invOf_eq_inv, smul_eq_mul, inv_mul_eq_div]

end TauCeti.SierpinskiGasket
