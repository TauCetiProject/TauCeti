/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Interval cells

`TauCeti.intervalCell` realizes a nondegenerate real interval as a simplex in the
one-dimensional Euclidean space used for finite element meshes. Its closed and open
interiors are characterized by inequalities on the single coordinate.
-/

public section

open Affine MeasureTheory

namespace TauCeti

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "pt" => (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : ℝ → E)

/-- The one-dimensional simplex with ordered endpoints `a < b`. -/
noncomputable def intervalCell (a b : ℝ) (hab : a < b) : Simplex ℝ E 1 :=
  ⟨![pt a, pt b], affineIndependent_of_ne ℝ fun e ↦
    hab.ne (congrArg (fun x : E ↦ x 0) e)⟩

variable {a b : ℝ} {hab : a < b} {x : E}

/-- The first vertex is the left endpoint. -/
@[simp]
theorem intervalCell_points_zero : (intervalCell a b hab).points 0 = pt a :=
  (rfl)

/-- The second vertex is the right endpoint. -/
@[simp]
theorem intervalCell_points_one : (intervalCell a b hab).points 1 = pt b :=
  (rfl)

private noncomputable def intervalCoord : E ≃ᵃ[ℝ] ℝ :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toLinearEquiv.toAffineEquiv

private theorem intervalCoord_apply (x : E) : intervalCoord x = x 0 :=
  (rfl)

/-- Membership in the closed cell includes both endpoints. -/
@[simp]
theorem mem_closedInterior_intervalCell :
    x ∈ (intervalCell a b hab).closedInterior ↔ a ≤ x 0 ∧ x 0 ≤ b := by
  rw [Simplex.mem_closedInterior_iff_wbtw, ← intervalCoord.wbtw_map_iff,
    intervalCell_points_zero, intervalCell_points_one]
  simp only [intervalCoord_apply, wbtw_iff_of_le hab.le]

/-- Membership in the open simplex excludes both endpoints. -/
@[simp]
theorem mem_interior_intervalCell :
    x ∈ (intervalCell a b hab).interior ↔ a < x 0 ∧ x 0 < b := by
  rw [Simplex.mem_interior_iff_sbtw, ← intervalCoord.sbtw_map_iff,
    intervalCell_points_zero, intervalCell_points_one]
  simp only [intervalCoord_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ Sbtw.of_lt_of_lt hx.1 hx.2⟩
  have h := (wbtw_iff_of_le hab.le).mp hx.wbtw
  exact ⟨h.1.lt_of_ne hx.left_ne, h.2.lt_of_ne hx.right_ne.symm⟩

/-- The Lebesgue measure of the closed interval cell is its length. -/
@[simp]
theorem volume_real_closedInterior_intervalCell :
    volume.real (intervalCell a b hab).closedInterior = b - a := by
  rw [← Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
    Simplex.volume_eq_dist, intervalCell_points_zero, intervalCell_points_one,
    EuclideanSpace.dist_fin_one]
  simp [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab.le)]

end TauCeti
