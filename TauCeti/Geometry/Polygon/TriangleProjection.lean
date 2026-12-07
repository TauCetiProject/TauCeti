/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.Geometry.Polygon.RegularProjection

import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Determinant linear forms for polygon projections

The shared determinant linear form vanishes on differences of points projecting onto the
same supporting line. The Gauss-code analysis of triangle moves uses the determinant linear
form instead of reconstructing a private linear map.
-/

public section
open Set AffineMap Module
namespace Polygon
variable {K V P : Type*} [CommRing K]
  [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- The determinant linear form vanishes on differences of points with equal projections. -/
theorem detLinearForm_vsub_eq_zero_of_projAlong_eq (b : Basis (Fin 3) K V) (w : V)
    {u v p₀ : P} {d : V} (h : projAlong K p₀ d u = projAlong K p₀ d v) :
    b.detLinearForm w d (u -ᵥ v) = 0 := by
  obtain ⟨a, ha⟩ := projAlong_eq_projAlong_iff.mp h
  simp only [← ha, map_smul, Module.Basis.detLinearForm_apply_right, smul_zero]

/-- The determinant linear form with fixed directions EF and d vanishes on y -ᵥ X
when both points project onto the supporting line EF. -/
theorem detLinearForm_vsub_eq_zero_of_projAlong_lineMap_eq
    (b : Basis (Fin 3) K V) {X E F p₀ y : P} {d : V} {s₀ s : K}
    (hπX : projAlong K p₀ d X = projAlong K p₀ d (lineMap E F s₀))
    (hπy : projAlong K p₀ d y = projAlong K p₀ d (lineMap E F s)) :
    b.detLinearForm (F -ᵥ E) d (y -ᵥ X) = 0 := by
  have hEF : lineMap E F s -ᵥ lineMap E F s₀ = (s - s₀) • (F -ᵥ E) := by
    simp [lineMap_apply, vadd_vsub_vadd_cancel_right, sub_smul]
  have hexternal : b.detLinearForm (F -ᵥ E) d (lineMap E F s -ᵥ lineMap E F s₀) = 0 := by
    simp only [hEF, map_smul, Module.Basis.detLinearForm_apply_left, smul_zero]
  have hchord : y -ᵥ X = (y -ᵥ lineMap E F s) +
      (lineMap E F s -ᵥ lineMap E F s₀) - (X -ᵥ lineMap E F s₀) := by
    simp only [sub_eq_add_neg, neg_vsub_eq_vsub_rev, vsub_add_vsub_cancel]
  rw [hchord]
  simp only [map_add, map_sub, detLinearForm_vsub_eq_zero_of_projAlong_eq b _ hπy,
    hexternal, detLinearForm_vsub_eq_zero_of_projAlong_eq b _ hπX, add_zero, sub_self]

end Polygon
