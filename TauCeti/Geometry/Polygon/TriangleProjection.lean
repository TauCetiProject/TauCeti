/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Geometry.Polygon.RegularProjection

import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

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

namespace TauCeti

variable {K V P : Type*} [CommRing K]
  [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- The determinant with fixed directions EF and d is a linear form. Once the projection of
X lies on EF, it vanishes on y -ᵥ X for every y projecting onto that supporting line. -/
theorem exists_linearMap_det_eq_and_eq_zero_of_projAlong_lineMap_eq
    (b : Basis (Fin 3) K V) {X E F p₀ : P} {d : V} {s₀ : K}
    (hπX : Polygon.projAlong K p₀ d X =
      Polygon.projAlong K p₀ d (lineMap E F s₀)) :
    ∃ L : V →ₗ[K] K, (∀ v, L v = b.det ![v, F -ᵥ E, d]) ∧
      ∀ (y : P) (s : K), Polygon.projAlong K p₀ d y =
        Polygon.projAlong K p₀ d (lineMap E F s) → L (y -ᵥ X) = 0 := by
  let w := F -ᵥ E
  let L := b.det.toMultilinearMap.toLinearMap ![0, w, d] 0
  have hL (v : V) : L v = b.det ![v, w, d] := by
    rw [MultilinearMap.toLinearMap_apply, AlternatingMap.coe_multilinearMap]
    congr 1
    ext k
    fin_cases k <;> simp [Function.update]
  have hLw : L w = 0 := by
    rw [hL]
    exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  have hLd : L d = 0 := by
    rw [hL]
    exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 2) (by simp) (by decide)
  refine ⟨L, hL, ?_⟩
  intro y s hy
  have hheight {u v : P} (h : Polygon.projAlong K p₀ d u =
      Polygon.projAlong K p₀ d v) : L (u -ᵥ v) = 0 := by
    obtain ⟨a, ha⟩ := Polygon.projAlong_eq_projAlong_iff.mp h
    simp only [← ha, map_smul, hLd, smul_zero]
  have hEF : lineMap E F s -ᵥ lineMap E F s₀ = (s - s₀) • w := by
    simp [lineMap_apply, vadd_vsub_vadd_cancel_right, sub_smul, w]
  have hexternal : L (lineMap E F s -ᵥ lineMap E F s₀) = 0 := by
    simp [hEF, map_smul, hLw]
  have hchord : y -ᵥ X = (y -ᵥ lineMap E F s) +
      (lineMap E F s -ᵥ lineMap E F s₀) - (X -ᵥ lineMap E F s₀) := by
    simp only [sub_eq_add_neg, neg_vsub_eq_vsub_rev, vsub_add_vsub_cancel]
  rw [hchord]
  simp only [map_add, map_sub, hheight hy, hexternal, hheight hπX,
    add_zero, sub_self]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The oriented sides AC and CB give opposite determinant signs when their
points are joined along the kernel of the crossing linear form. -/
private theorem linearMap_mul_neg_and_sign_eq_neg_of_lineMap {A B C : P} {r t : K}
    (L : V →ₗ[K] K) (hr : r < 1) (ht : 0 < t)
    (hchord : L (lineMap C B t -ᵥ lineMap A C r) = 0)
    (hne : L (C -ᵥ A) ≠ 0) :
    L (C -ᵥ A) * L (B -ᵥ C) < 0 ∧
      SignType.sign (L (B -ᵥ C)) = -SignType.sign (L (C -ᵥ A)) := by
  have hbalance : (1 - r) * L (C -ᵥ A) + t * L (B -ᵥ C) = 0 := by
    rw [← vsub_add_vsub_cancel (lineMap C B t) C (lineMap A C r)] at hchord
    simp only [lineMap_vsub_left, right_vsub_lineMap, map_add, map_smul,
      smul_eq_mul] at hchord
    linarith
  have hpositive : 0 < (1 - r) * (L (C -ᵥ A)) ^ 2 :=
    mul_pos (sub_pos.mpr hr) (sq_pos_of_ne_zero hne)
  have hproduct : L (C -ᵥ A) * L (B -ᵥ C) < 0 := by
    by_contra h
    have hnonneg := mul_nonneg ht.le (le_of_not_gt h)
    have hzero : (1 - r) * (L (C -ᵥ A)) ^ 2 +
        t * (L (C -ᵥ A) * L (B -ᵥ C)) = 0 := by
      linear_combination (L (C -ᵥ A)) * hbalance
    linarith
  have heq : t * L (B -ᵥ C) = -((1 - r) * L (C -ᵥ A)) := by
    linarith [hbalance]
  refine ⟨hproduct, ?_⟩
  simpa [Left.sign_neg, sign_mul, sign_pos ht, sign_pos (sub_pos.mpr hr)] using
    congrArg SignType.sign heq

/-- The supporting lines AC and CB have opposite signed determinants at two
projected coincidences with one external line when r < 1, 0 < t, and the
AC crossing determinant is nonzero. The external line parameters are
unrestricted and may occur in either order. -/
theorem det_mul_det_neg_and_sign_det_eq_neg_of_projAlong_lineMap_eq (b : Basis (Fin 3) K V)
    {A B C E F p₀ : P} {d : V} {r t s₀ s₁ : K}
    (hr : r < 1) (ht : 0 < t)
    (hπ₀ : Polygon.projAlong K p₀ d (lineMap A C r) =
      Polygon.projAlong K p₀ d (lineMap E F s₀))
    (hπ₁ : Polygon.projAlong K p₀ d (lineMap C B t) =
      Polygon.projAlong K p₀ d (lineMap E F s₁))
    (hne : b.det ![C -ᵥ A, F -ᵥ E, d] ≠ 0) :
    b.det ![C -ᵥ A, F -ᵥ E, d] * b.det ![B -ᵥ C, F -ᵥ E, d] < 0 ∧
      SignType.sign (b.det ![B -ᵥ C, F -ᵥ E, d]) =
        -SignType.sign (b.det ![C -ᵥ A, F -ᵥ E, d]) := by
  obtain ⟨L, hL, hzero⟩ :=
    exists_linearMap_det_eq_and_eq_zero_of_projAlong_lineMap_eq b hπ₀
  have hchord := hzero (lineMap C B t) s₁ hπ₁
  simpa only [hL] using
    linearMap_mul_neg_and_sign_eq_neg_of_lineMap L hr ht hchord
      (by simpa only [hL] using hne)

end TauCeti
