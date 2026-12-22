/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.Hole
public import TauCeti.Examples.Dynamics.Billiard.UnitSquare
import TauCeti.Analysis.Complex.PlaneSeparation.Convex
import TauCeti.Topology.Closure

/-!
# A square billiard table with a square hole

The square `[0, 3] × [0, 3]` minus the open square `(1, 2) × (1, 2)` is a polygonal billiard table
with `h = 1` hole and `n = 8` vertices (`TauCeti.Examples.SquareAnnulus.squareAnnulusTable`). Its
interior angles are `π / 2` at the four vertices of the outer square and `3 * π / 2` at the four
vertices of the hole, and their sum is `8 * π = (n - 2 + 2 * h) * π`.

The two boundary polygons are the squares `TauCeti.Examples.UnitSquare.square a ha b`, the images
of the unit square polygon under the maps `z ↦ a * z + b` for `(a, b) = (3, 0)` and
`(a, b) = (1, 1 + i)`.
-/

open Complex Set
open scoped Real

public noncomputable section

namespace TauCeti.Examples.SquareAnnulus

open UnitSquare

/-- The open square `(0, 3) × (0, 3)`. -/
abbrev openSquare : Set ℂ := Ioo 0 3 ×ℂ Ioo 0 3

/-- The closed square `[1, 2] × [1, 2]`. -/
abbrev closedHole : Set ℂ := Icc 1 2 ×ℂ Icc 1 2

theorem isOpen_openSquare : IsOpen openSquare :=
  isOpen_Ioo.reProdIm isOpen_Ioo

theorem isClosed_closedHole : IsClosed closedHole :=
  isClosed_Icc.reProdIm isClosed_Icc

theorem closedHole_subset : closedHole ⊆ openSquare := fun z ⟨h₁, h₂⟩ =>
  ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ⟨by linarith [h₂.1], by linarith [h₂.2]⟩⟩

/-- The open square minus the closed hole is connected: it is the union of four overlapping open
rectangles. -/
theorem isConnected_openSquare_sdiff : IsConnected (openSquare \ closedHole) := by
  have hrect (a b c d : ℝ) : IsPreconnected (Ioo a b ×ℂ Ioo c d) :=
    (((convex_Ioo a b).linear_preimage reLm).inter
      ((convex_Ioo c d).linear_preimage imLm)).isPreconnected
  have heq : openSquare \ closedHole = ((Ioo 0 1 ×ℂ Ioo 0 3 ∪ Ioo 0 3 ×ℂ Ioo 0 1) ∪
      Ioo 2 3 ×ℂ Ioo 0 3) ∪ Ioo 0 3 ×ℂ Ioo 2 3 := by
    ext z
    simp only [mem_sdiff, mem_union, mem_reProdIm, mem_Ioo, mem_Icc]
    grind
  refine ⟨⟨⟨1 / 2, 1 / 2⟩, by norm_num [mem_reProdIm]⟩, ?_⟩
  rw [heq]
  refine ((IsPreconnected.union ⟨1 / 2, 1 / 2⟩ ?_ ?_ (hrect _ _ _ _) (hrect _ _ _ _)).union
    ⟨5 / 2, 1 / 2⟩ ?_ ?_ (hrect _ _ _ _)).union ⟨1 / 2, 5 / 2⟩ ?_ ?_ (hrect _ _ _ _) <;>
  norm_num [mem_reProdIm]

/-- The closed square `[0, 3] × [0, 3]` minus the open square `(1, 2) × (1, 2)` is the closure of
the open square minus the closed hole. -/
theorem closure_openSquare_sdiff :
    closure (openSquare \ closedHole) = Icc 0 3 ×ℂ Icc 0 3 \ Ioo 1 2 ×ℂ Ioo 1 2 := by
  rw [isOpen_openSquare.closure_sdiff_of_isClosed isClosed_closedHole closedHole_subset,
    closure_reProdIm, interior_reProdIm, closure_Ioo (by norm_num), interior_Icc]

/-- The interior of the table is the open square minus the closed hole. -/
theorem interior_closure_openSquare_sdiff :
    interior (closure (openSquare \ closedHole)) = openSquare \ closedHole := by
  rw [closure_openSquare_sdiff, sdiff_eq, interior_inter, interior_compl, interior_reProdIm,
    interior_Icc, closure_reProdIm, closure_Ioo (by norm_num), ← sdiff_eq]

/-- The outer square polygon bounds `[0, 3] × [0, 3]`. -/
private theorem mem_boundary_outer {z : ℂ} :
    z ∈ (square 3 (by norm_num) 0).toPolygon.boundary ℝ ↔
      z ∈ Icc 0 3 ×ℂ Icc 0 3 \ Ioo 0 3 ×ℂ Ioo 0 3 := by
  rw [boundary_square (by norm_num), (isClosed_rectangle _ _).frontier_eq,
    interior_rectangle (by norm_num) (by norm_num), Rectangle]
  norm_num [uIcc_of_le]

/-- The inner square polygon bounds `[1, 2] × [1, 2]`. -/
private theorem mem_boundary_inner {z : ℂ} :
    z ∈ (square 1 one_ne_zero (1 + I)).toPolygon.boundary ℝ ↔
      z ∈ Icc 1 2 ×ℂ Icc 1 2 \ Ioo 1 2 ×ℂ Ioo 1 2 := by
  rw [boundary_square one_pos, (isClosed_rectangle _ _).frontier_eq,
    interior_rectangle (by norm_num) (by norm_num), Rectangle]
  norm_num [uIcc_of_le]

/-- **The square `[0, 3] × [0, 3]` with the open hole `(1, 2) × (1, 2)`** as a polygonal billiard
table. -/
def squareAnnulusTable : PolygonalTable where
  numHoles := 1
  component := ![square 3 (by norm_num) 0, square 1 one_ne_zero (1 + I)]
  pairwise_disjoint_boundary := by
    have h : Disjoint ((square 3 (by norm_num) 0).toPolygon.boundary ℝ)
        ((square 1 one_ne_zero (1 + I)).toPolygon.boundary ℝ) := by
      refine Set.disjoint_left.2 fun z h₁ h₂ => ?_
      rw [mem_boundary_outer] at h₁
      rw [mem_boundary_inner] at h₂
      simp only [mem_sdiff, mem_reProdIm, mem_Icc, mem_Ioo] at h₁ h₂
      grind
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact h.symm
    · exact absurd rfl hij
  carrier := closure (openSquare \ closedHole)
  isCompact_carrier := by
    rw [closure_openSquare_sdiff]
    exact (isCompact_Icc.reProdIm isCompact_Icc).diff (isOpen_Ioo.reProdIm isOpen_Ioo)
  isConnected_interior := by
    rw [interior_closure_openSquare_sdiff]
    exact isConnected_openSquare_sdiff
  closure_interior := by rw [interior_closure_openSquare_sdiff]
  frontier_carrier := by
    rw [isClosed_closure.frontier_eq, interior_closure_openSquare_sdiff, closure_openSquare_sdiff]
    ext z
    rw [mem_iUnion, Fin.exists_fin_two]
    -- The two components are the entries of `![…]`, which `Matrix.cons_val` evaluates.
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mem_boundary_outer, mem_boundary_inner]
    simp only [mem_sdiff, mem_reProdIm, mem_Icc, mem_Ioo]
    grind

/-- The outer boundary polygon of the table is the square of side `3`. -/
theorem component_squareAnnulusTable_zero :
    squareAnnulusTable.component 0 = square 3 (by norm_num) 0 :=
  (rfl)

/-- The inner boundary polygon of the table is the unit square translated by `1 + i`. -/
theorem component_squareAnnulusTable_last :
    squareAnnulusTable.component (Fin.last _) = square 1 one_ne_zero (1 + I) :=
  (rfl)

/-- The carrier of the table is the closed square minus the open hole. -/
theorem carrier_squareAnnulusTable :
    squareAnnulusTable.carrier = Icc 0 3 ×ℂ Icc 0 3 \ Ioo 1 2 ×ℂ Ioo 1 2 :=
  closure_openSquare_sdiff

/-- The table has one hole. -/
theorem numHoles_squareAnnulusTable : squareAnnulusTable.numHoles = 1 :=
  (rfl)

/-- The table has eight vertices. -/
theorem ncard_vertexSet_squareAnnulusTable : squareAnnulusTable.vertexSet.ncard = 8 := by
  rw [PolygonalTable.ncard_vertexSet, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  -- By definition there are `numHoles + 1 = 2` boundary polygons, each a square with `4` vertices,
  -- so the sum `4 + 4` reduces to `8`.
  exact Fin.sum_univ_two fun i => (squareAnnulusTable.component i).numVertices

/-- The outer polygon of the table is the square of side `3`. -/
theorem outerIndex_squareAnnulusTable : squareAnnulusTable.outerIndex = 0 := by
  refine (PolygonalTable.carrier_subset_filledHull_iff.1 ?_).symm
  rw [component_squareAnnulusTable_zero, ← PolygonalTable.ofSimplePolygon_carrier,
    carrier_ofSimplePolygon_square (by norm_num), carrier_squareAnnulusTable, Rectangle]
  refine sdiff_subset.trans ?_
  norm_num [uIcc_of_le]

/-- **The interior angles at the outer square are `π / 2`.** -/
theorem interiorAngle_outer (j : Fin 4) :
    squareAnnulusTable.interiorAngle (3 * squarePolygon j) = π / 2 := by
  have hv : (square 3 (by norm_num) 0).toPolygon j = 3 * squarePolygon j := by
    simp [square_toPolygon_apply]
  have hmem := hv ▸ (square 3 (by norm_num) 0).toPolygon.apply_mem_boundary ℝ j
  have h := squareAnnulusTable.interiorAngle_component_outerIndex (p := 3 * squarePolygon j)
  rw [outerIndex_squareAnnulusTable, component_squareAnnulusTable_zero] at h
  refine (h hmem).trans ?_
  have h' := interiorAngle_square (a := 3) (by norm_num) 0 j
  rwa [hv] at h'

/-- **The interior angles at the hole are `3 * π / 2`.** -/
theorem interiorAngle_hole (j : Fin 4) :
    squareAnnulusTable.interiorAngle (squarePolygon j + (1 + I)) = 3 * π / 2 := by
  have hv : (square 1 one_ne_zero (1 + I)).toPolygon j = squarePolygon j + (1 + I) := by
    simp [square_toPolygon_apply]
  -- The table has `numHoles = 1` by definition, so its outer index `0` is not `Fin.last 1`.
  have hi : Fin.last squareAnnulusTable.numHoles ≠ squareAnnulusTable.outerIndex := by
    rw [outerIndex_squareAnnulusTable]
    exact Fin.last_pos.ne'
  have h := PolygonalTable.interiorAngle_component_of_ne_outerIndex hi
    (p := squarePolygon j + (1 + I))
  rw [component_squareAnnulusTable_last] at h
  refine (h (hv ▸ (square 1 one_ne_zero (1 + I)).toPolygon.apply_mem_boundary ℝ j)).trans ?_
  have h' := interiorAngle_square one_pos (1 + I) j
  rw [hv] at h'
  refine (congrArg (2 * π - ·) h').trans ?_
  ring

/-- **The interior angles sum to `8 * π = (8 - 2 + 2) * π`.** -/
theorem sum_interiorAngle_squareAnnulusTable :
    ∑ s : squareAnnulusTable.Side, squareAnnulusTable.interiorAngle s.start = 8 * π := by
  rw [PolygonalTable.sum_interiorAngle, ncard_vertexSet_squareAnnulusTable,
    numHoles_squareAnnulusTable]
  norm_num

end TauCeti.Examples.SquareAnnulus
