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
# The determinant signs at the two sides of a triangle cap

Actual projected coincidences on AC and CB with one external line imply that
the determinants for the oriented sides AC and CB have opposite signs, provided
the first determinant is nonzero. The external parameters may occur in either order.

The oriented coefficients require only r < 1 and 0 < t; the other endpoint
bounds of the two line parameters are unnecessary.
-/

public section

open Set AffineMap Module

namespace TauCeti

section DeterminantCalculation

variable {K V P : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- The oriented sides AC and CB give opposite determinant signs when their
points are joined along the kernel of the crossing linear form. -/
private theorem triangle_cap_linearForm_mul_neg {A B C : P} {r t : K}
    (L : V →ₗ[K] K) (hr : r < 1) (ht : 0 < t)
    (hchord : L (lineMap C B t -ᵥ lineMap A C r) = 0)
    (hne : L (C -ᵥ A) ≠ 0) :
    L (C -ᵥ A) * L (B -ᵥ C) < 0 ∧
      SignType.sign (L (B -ᵥ C)) = -SignType.sign (L (C -ᵥ A)) := by
  have hbalance : (1 - r) * L (C -ᵥ A) + t * L (B -ᵥ C) = 0 := by
    rw [← vsub_add_vsub_cancel (lineMap C B t) C (lineMap A C r),
      lineMap_vsub_left, right_vsub_lineMap, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at hchord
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
  have hsign := congrArg SignType.sign heq
  rw [sign_mul, sign_pos ht, one_mul, Left.sign_neg, sign_mul,
    sign_pos (sub_pos.mpr hr), one_mul] at hsign
  exact ⟨hproduct, hsign⟩

/-- Crossing-height equalities reduce the cap determinant calculation to a linear form. -/
private theorem triangle_cap_det_mul_neg (b : Basis (Fin 3) K V)
    {A B C E F : P} {d : V} {r t s₀ s₁ h₀ h₁ : K}
    (hr : r < 1) (ht : 0 < t)
    (hx : h₀ • d = lineMap A C r -ᵥ lineMap E F s₀)
    (hy : h₁ • d = lineMap C B t -ᵥ lineMap E F s₁)
    (hne : b.det ![C -ᵥ A, F -ᵥ E, d] ≠ 0) :
    b.det ![C -ᵥ A, F -ᵥ E, d] * b.det ![B -ᵥ C, F -ᵥ E, d] < 0 ∧
      SignType.sign (b.det ![B -ᵥ C, F -ᵥ E, d]) =
        -SignType.sign (b.det ![C -ᵥ A, F -ᵥ E, d]) := by
  let w := F -ᵥ E
  let L := b.det.toMultilinearMap.toLinearMap ![0, w, d] 0
  have hL (v : V) : L v = b.det ![v, w, d] := by
    rw [MultilinearMap.toLinearMap_apply, AlternatingMap.coe_multilinearMap]
    congr 1
    funext k
    fin_cases k <;> rfl
  have hLw : L w = 0 := by
    rw [hL]
    exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hLd : L d = 0 := by
    rw [hL]
    exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have hheight₀ : L (lineMap A C r -ᵥ lineMap E F s₀) = 0 := by
    rw [← hx, map_smul, hLd, smul_zero]
  have hheight₁ : L (lineMap C B t -ᵥ lineMap E F s₁) = 0 := by
    rw [← hy, map_smul, hLd, smul_zero]
  have hexternal : L (lineMap E F s₁ -ᵥ lineMap E F s₀) = 0 := by
    rw [lineMap_apply, lineMap_apply, vadd_vsub_vadd_cancel_right, ← sub_smul,
      map_smul, hLw, smul_zero]
  have hchord : L (lineMap C B t -ᵥ lineMap A C r) = 0 := by
    rw [← vsub_add_vsub_cancel (lineMap C B t) (lineMap E F s₁),
      ← vsub_add_vsub_cancel (lineMap E F s₁) (lineMap E F s₀), map_add, map_add,
      hheight₁, hexternal, ← neg_vsub_eq_vsub_rev, map_neg, hheight₀]
    simp
  simpa only [hL] using
    triangle_cap_linearForm_mul_neg L hr ht hchord (by simpa only [hL] using hne)

end DeterminantCalculation

variable {K V P : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- The supporting lines AC and CB have opposite signed determinants at two
projected coincidences with one external line when r < 1 and 0 < t. The
external line parameters are unrestricted and may occur in either order. -/
theorem triangle_cap_projAlong_det_mul_neg (b : Basis (Fin 3) K V)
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
  obtain ⟨h₀, hh₀⟩ := Polygon.projAlong_eq_projAlong_iff.mp hπ₀
  obtain ⟨h₁, hh₁⟩ := Polygon.projAlong_eq_projAlong_iff.mp hπ₁
  exact triangle_cap_det_mul_neg b hr ht hh₀ hh₁ hne

end TauCeti
