/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Determinant linear forms and affine line-map signs -/

public section
open AffineMap Module

namespace Module.Basis
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The determinant linear form with fixed second and third directions. -/
def detLinearForm (b : Basis (Fin 3) K V) (w d : V) : V →ₗ[K] K :=
  b.det.toMultilinearMap.toLinearMap ![0, w, d] 0

@[simp] theorem detLinearForm_apply (b : Basis (Fin 3) K V) (w d v : V) :
    b.detLinearForm w d v = b.det ![v, w, d] := by
  rw [detLinearForm, MultilinearMap.toLinearMap_apply, AlternatingMap.coe_multilinearMap]
  congr 1
  ext k
  fin_cases k <;> simp [Function.update]

theorem detLinearForm_apply_left (b : Basis (Fin 3) K V) (w d : V) :
    b.detLinearForm w d w = 0 := by
  rw [detLinearForm_apply]
  exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)

theorem detLinearForm_apply_right (b : Basis (Fin 3) K V) (w d : V) :
    b.detLinearForm w d d = 0 := by
  rw [detLinearForm_apply]
  exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 2) (by simp) (by decide)

end Module.Basis

namespace LinearMap
variable {K V P : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [AddTorsor V P] [LinearOrder K] [IsStrictOrderedRing K]

/-- A linear form has a negative product on AC and CB when it vanishes on the difference
between lineMap A C r and lineMap C B t, with r < 1, 0 < t, and a nonzero value on AC. -/
theorem mul_neg_of_lineMap {A B C : P} {r t : K}
    (L : V →ₗ[K] K) (hr : r < 1) (ht : 0 < t)
    (hchord : L (lineMap C B t -ᵥ lineMap A C r) = 0)
    (hne : L (C -ᵥ A) ≠ 0) :
    L (C -ᵥ A) * L (B -ᵥ C) < 0 := by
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
  exact hproduct

/-- A linear form has opposite signs on AC and CB under the line-map chord hypotheses. -/
theorem sign_eq_neg_of_lineMap {A B C : P} {r t : K}
    (L : V →ₗ[K] K) (hr : r < 1) (ht : 0 < t)
    (hchord : L (lineMap C B t -ᵥ lineMap A C r) = 0)
    (hne : L (C -ᵥ A) ≠ 0) :
    SignType.sign (L (B -ᵥ C)) = -SignType.sign (L (C -ᵥ A)) := by
  have hproduct := L.mul_neg_of_lineMap hr ht hchord hne
  rcases mul_neg_iff.mp hproduct with ⟨hAC, hCB⟩ | ⟨hAC, hCB⟩
  · simp [sign_neg hCB, sign_pos hAC]
  · simp [sign_pos hCB, sign_neg hAC]

end LinearMap
