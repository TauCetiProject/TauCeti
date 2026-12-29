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
(`coord_cornerBasis_corner`).

The cell map `Fᵢ` halves the coordinates and adds `1/2` to the `i`-th one
(`coord_cornerBasis_cellMap`). So the cell `Fᵢ(T)` of the solid triangle `T` is the part of `T`
where the `i`-th coordinate is at least `1/2` (`cellMap_image_convexHull`).

## Main definitions

* `TauCeti.SierpinskiGasket.cornerBasis`: the corners, as an affine basis of the plane.
-/

public section

noncomputable section

open Set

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

/-- The cell map `Fᵢ` halves every barycentric coordinate and adds `1/2` to the `i`-th one. -/
theorem coord_cornerBasis_cellMap (i j : Fin 3) (x : Plane) :
    cornerBasis.coord j (cellMap i x) = (cornerBasis.coord j x + if j = i then 1 else 0) / 2 := by
  rw [cellMap_apply, AffineMap.map_midpoint, midpoint_eq_smul_add, coord_cornerBasis_corner,
    invOf_eq_inv, smul_eq_mul]
  ring

/-- The solid triangle is the set of points with nonnegative barycentric coordinates. -/
theorem mem_convexHull_range_corner_iff {x : Plane} :
    x ∈ convexHull ℝ (range corner) ↔ ∀ i, 0 ≤ cornerBasis.coord i x := by
  rw [← coe_cornerBasis, cornerBasis.convexHull_eq_nonneg_coord, mem_ofPred_eq]

/-- The image of the solid triangle under the cell map `Fᵢ` is the part of the triangle where the
`i`-th barycentric coordinate is at least `1/2`. -/
theorem cellMap_image_convexHull (i : Fin 3) :
    cellMap i '' convexHull ℝ (range corner) =
      {x ∈ convexHull ℝ (range corner) | 1 / 2 ≤ cornerBasis.coord i x} := by
  ext x
  -- Every point `x` is `Fᵢ y` for the reflection `y` of `pᵢ` in `x`.
  obtain ⟨y, rfl⟩ : ∃ y, cellMap i y = x :=
    ⟨Equiv.pointReflection x (corner i), by
      rw [cellMap_apply, midpoint_pointReflection_right]⟩
  refine (cellMap_injective i).mem_set_image.trans ?_
  simp only [mem_ofPred_eq, mem_convexHull_range_corner_iff, coord_cornerBasis_cellMap, ite_true]
  constructor
  · refine fun h ↦ ⟨fun j ↦ ?_, by linarith [h i]⟩
    have := h j
    split_ifs <;> linarith
  · rintro ⟨h, hi⟩ j
    have := h j
    split_ifs at this with hj
    · subst hj
      linarith
    · linarith

end TauCeti.SierpinskiGasket
