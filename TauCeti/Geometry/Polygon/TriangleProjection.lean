/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.LinearForm
public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.Geometry.Polygon.RegularProjection

import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Crossing determinant signs for a triangle move

A triangle move replaces the side AB of a triangle ABC by the oriented sides AC and CB.
An external edge EF meets their images under `Polygon.projAlong`, with projection direction d.
The signed determinant `b.det ![edge, F -ᵥ E, d]` is the crossing determinant used in
`TauCeti.Geometry.Polygon.Crossing`. When the two projected coincidences occur at
`lineMap A C r` and `lineMap C B t`, the determinants for AC and CB have opposite signs.
The sign calculation uses r < 1, 0 < t, and a nonzero determinant for AC.

The shared determinant linear form vanishes on differences of points projecting onto the
same supporting line EF. It is also consumed by the Gauss-code analysis of triangle moves.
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

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The supporting lines AC and CB have a negative product of determinants at two
projected coincidences with one external line when r < 1, 0 < t, and the
AC crossing determinant is nonzero. The external line parameters are
unrestricted and may occur in either order. -/
theorem det_mul_det_neg_of_projAlong_lineMap_eq (b : Basis (Fin 3) K V)
    {A B C E F p₀ : P} {d : V} {r t s₀ s₁ : K}
    (hr : r < 1) (ht : 0 < t)
    (hπ₀ : Polygon.projAlong K p₀ d (lineMap A C r) =
      Polygon.projAlong K p₀ d (lineMap E F s₀))
    (hπ₁ : Polygon.projAlong K p₀ d (lineMap C B t) =
      Polygon.projAlong K p₀ d (lineMap E F s₁))
    (hne : b.det ![C -ᵥ A, F -ᵥ E, d] ≠ 0) :
    b.det ![C -ᵥ A, F -ᵥ E, d] * b.det ![B -ᵥ C, F -ᵥ E, d] < 0 := by
  have hchord := detLinearForm_vsub_eq_zero_of_projAlong_lineMap_eq b hπ₀ hπ₁
  simpa only [Module.Basis.detLinearForm_apply] using
    (b.detLinearForm (F -ᵥ E) d).mul_neg_of_lineMap hr ht hchord
      (by simpa only [Module.Basis.detLinearForm_apply] using hne)

/-- The supporting lines AC and CB have opposite determinant signs at two projected coincidences
with one external line. Its parameters are unrestricted and may occur in either order. -/
theorem sign_det_eq_neg_of_projAlong_lineMap_eq (b : Basis (Fin 3) K V)
    {A B C E F p₀ : P} {d : V} {r t s₀ s₁ : K}
    (hr : r < 1) (ht : 0 < t)
    (hπ₀ : Polygon.projAlong K p₀ d (lineMap A C r) =
      Polygon.projAlong K p₀ d (lineMap E F s₀))
    (hπ₁ : Polygon.projAlong K p₀ d (lineMap C B t) =
      Polygon.projAlong K p₀ d (lineMap E F s₁))
    (hne : b.det ![C -ᵥ A, F -ᵥ E, d] ≠ 0) :
    SignType.sign (b.det ![B -ᵥ C, F -ᵥ E, d]) =
      -SignType.sign (b.det ![C -ᵥ A, F -ᵥ E, d]) := by
  have hchord := detLinearForm_vsub_eq_zero_of_projAlong_lineMap_eq b hπ₀ hπ₁
  simpa only [Module.Basis.detLinearForm_apply] using
    (b.detLinearForm (F -ᵥ E) d).sign_eq_neg_of_lineMap hr ht hchord
      (by simpa only [Module.Basis.detLinearForm_apply] using hne)

end Polygon
