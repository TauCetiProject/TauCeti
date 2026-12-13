/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Toric.Algebraic.Surface.RayCycle

import Mathlib.Tactic.FinCases
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The ray cycle of the projective plane

This file constructs the ray cycle `TauCeti.Toric.RayCycle.projectivePlane` of `ℙ²`, with
primitive ray generators `u_0 = (1, 0)`, `u_1 = (0, 1)`, `u_2 = (-1, -1)` indexed by `ZMod 3`,
and checks its wall coefficients, boundary intersection degrees, counterclockwise and clockwise
area identities, and cut dependence when `∑ s_j u_j ≠ 0`.
-/

public section

namespace TauCeti.Toric.RayCycle

/-- The ray cycle of `ℙ²`, with primitive rays `u_0 = (1, 0)`, `u_1 = (0, 1)`, `u_2 = (-1, -1)`,
indexed by `ZMod 3`. -/
def projectivePlane :
    RayCycle (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ) 3 (ZMod 3) where
  ray j := if j = 0 then ![1, 0] else if j = 1 then ![0, 1] else ![-1, -1]
  det_succ j := by
    rw [Matrix.detRowAlternating_fin_two]
    fin_cases j <;> simp +decide

/-- The `0`-th primitive ray of `ℙ²` is `(1, 0)`. -/
@[simp]
theorem projectivePlane_ray_zero : projectivePlane 0 = ![1, 0] := (rfl)

/-- The `1`-st primitive ray of `ℙ²` is `(0, 1)`. -/
@[simp]
theorem projectivePlane_ray_one : projectivePlane 1 = ![0, 1] := (rfl)

/-- The `2`-nd primitive ray of `ℙ²` is `(-1, -1)`. -/
@[simp]
theorem projectivePlane_ray_two : projectivePlane 2 = ![-1, -1] := (rfl)

/-- Every wall coefficient of `ℙ²` is `-1`, so every boundary line has self-intersection `1`. -/
@[simp]
theorem projectivePlane_wallCoeff (j : ZMod 3) : projectivePlane.wallCoeff j = -1 := by
  rw [wallCoeff_def, Matrix.detRowAlternating_fin_two]
  fin_cases j <;> simp +decide

/-- On `ℙ²`, a boundary line has intersection degree `1` with every boundary line. -/
theorem projectivePlane_classDegree_rayDivisorClass (i j : ZMod 3) :
    projectivePlane.classDegree (Module.finrank_fin_fun ℤ) (projectivePlane.rayDivisorClass i) j =
      1 := by
  rw [classDegree_rayDivisorClass, divisorDegree_apply, projectivePlane_wallCoeff]
  obtain ⟨i, rfl⟩ := (ZMod.finEquiv 3).surjective i
  obtain ⟨j, rfl⟩ := (ZMod.finEquiv 3).surjective j
  fin_cases i <;> fin_cases j <;> simp +decide [Finsupp.single_apply, vadd_eq_add]

/-- On `ℙ²`, the counterclockwise area sum of the degrees `(1, 1, 1)` of a line is `1 = H²`, for
every cut. -/
theorem projectivePlane_cutAreaSum_rayDivisorClass (i₀ i : ZMod 3) :
    (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).cutAreaSum i₀
      (fun j ↦ projectivePlane.classDegree (Module.finrank_fin_fun ℤ)
        (projectivePlane.rayDivisorClass i) j • projectivePlane j) = 1 := by
  rw [cutAreaSum_classDegree, classIntersectionForm_rayDivisorClass_self, projectivePlane_wallCoeff,
    neg_neg]

/-- On `ℙ²`, the clockwise area sum of the degrees `(1, 1, 1)` of a line is `-1 = -H²`, for every
cut. -/
theorem projectivePlane_clockwiseAreaSum_rayDivisorClass (i₀ i : ZMod 3) :
    (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).clockwiseAreaSum i₀
      (fun j ↦ projectivePlane.classDegree (Module.finrank_fin_fun ℤ)
        (projectivePlane.rayDivisorClass i) j • projectivePlane j) = -1 := by
  rw [clockwiseAreaSum_classDegree, classIntersectionForm_rayDivisorClass_self,
    projectivePlane_wallCoeff, neg_neg]

/-- Without `∑ s_j u_j = 0` the area sum depends on the cut: on `ℙ²`, `s = (1, 1, 0)` gives
`1` when cut at `0` and `-1` when cut at `1`. -/
theorem projectivePlane_cut_dependence :
    (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).cutAreaSum 0
        (fun j ↦ (Pi.single 0 (1 : ℤ) + Pi.single 1 1 : ZMod 3 → ℤ) j •
          projectivePlane j) = 1 ∧
      (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).cutAreaSum 1
        (fun j ↦ (Pi.single 0 (1 : ℤ) + Pi.single 1 1 : ZMod 3 → ℤ) j •
          projectivePlane j) = -1 := by
  let w : ZMod 3 → Fin 2 → ℤ :=
    fun j ↦ (Pi.single 0 (1 : ℤ) + Pi.single 1 1 : ZMod 3 → ℤ) j • projectivePlane j
  have hw0 : w 0 = projectivePlane 0 := by simp [w]
  have hw1 : w 1 = projectivePlane 1 := by simp [w]
  have hw2 : w 2 = 0 := by simp [w, (by decide : (2 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 1)]
  have h0 : (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).cutAreaSum 0 w = 1 := by
    have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
    have h2 : (2 : Fin 3) = Fin.last 2 := rfl
    rw [AlternatingMap.cutAreaSum_def, Fin.sum_univ_three, Fin.sum_Ioi_zero, h1,
      Fin.sum_Ioi_succ, Fin.sum_Ioi_zero, Fin.sum_univ_two, Fin.sum_univ_one, h2, ← Fin.top_eq_last,
      Finset.Ioi_top]
    simp +decide [hw0, hw1, hw2, Matrix.detRowAlternating_fin_two]
  have hshift := (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).cutAreaSum_shift 0 w
  have hsum : ∑ j : ZMod 3, w j = projectivePlane 0 + projectivePlane 1 := by
    rw [TauCeti.sum_eq_sum_range_zmod_vadd w 0, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [hw0, hw1, hw2]
  rw [vadd_eq_add, add_zero, h0, hsum, hw0,
    Matrix.detRowAlternating.map_vecCons_add_right, Matrix.detRowAlternating.map_vecCons_self,
    zero_add] at hshift
  have h01 := projectivePlane.det_succ 0
  rw [vadd_eq_add, add_zero] at h01
  rw [h01, smul_eq_mul] at hshift
  exact ⟨h0, by linarith⟩

end TauCeti.Toric.RayCycle
