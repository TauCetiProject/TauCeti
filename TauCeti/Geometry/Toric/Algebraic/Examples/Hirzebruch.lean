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
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The ray cycles of Hirzebruch surfaces

This file constructs the ray cycle `TauCeti.Toric.RayCycle.hirzebruch k` of the Hirzebruch
surface `F_k`, with primitive ray generators `u_0 = (1, 0)`, `u_1 = (0, 1)`, `u_2 = (-1, -k)`,
`u_3 = (0, -1)` indexed by `ZMod 4`, and checks its wall coefficients and intersection numbers
for `F_0 = ℙ¹ × ℙ¹`.
-/

public section

namespace TauCeti.Toric.RayCycle

/-- The ray cycle of the Hirzebruch surface `F_k`, with primitive rays
`u_0 = (1, 0)`, `u_1 = (0, 1)`, `u_2 = (-1, -k)`, `u_3 = (0, -1)`, indexed by `ZMod 4`. -/
def hirzebruch (k : ℤ) :
    RayCycle (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ) 4 (ZMod 4) where
  ray j :=
    if j = 0 then ![1, 0] else if j = 1 then ![0, 1] else if j = 2 then ![-1, -k] else ![0, -1]
  det_succ j := by
    rw [Matrix.detRowAlternating_fin_two]
    obtain ⟨j, rfl⟩ := (ZMod.finEquiv 4).surjective j
    fin_cases j <;> simp +decide

/-- The `0`-th primitive ray of `F_k` is `(1, 0)`. -/
@[simp]
theorem hirzebruch_ray_zero (k : ℤ) : hirzebruch k 0 = ![1, 0] := by
  simp +decide [hirzebruch]

/-- The `1`-st primitive ray of `F_k` is `(0, 1)`. -/
@[simp]
theorem hirzebruch_ray_one (k : ℤ) : hirzebruch k 1 = ![0, 1] := by
  simp +decide [hirzebruch]

/-- The `2`-nd primitive ray of `F_k` is `(-1, -k)`. -/
@[simp]
theorem hirzebruch_ray_two (k : ℤ) : hirzebruch k 2 = ![-1, -k] := by
  simp +decide [hirzebruch]

/-- The `3`-rd primitive ray of `F_k` is `(0, -1)`. -/
@[simp]
theorem hirzebruch_ray_three (k : ℤ) : hirzebruch k 3 = ![0, -1] := by
  simp +decide [hirzebruch]

/-- The wall coefficients of `F_k` are `(0, -k, 0, k)`. -/
@[simp]
theorem hirzebruch_wallCoeff (k : ℤ) (j : ZMod 4) :
    (hirzebruch k).wallCoeff j =
      if j = 0 then 0 else if j = 1 then -k else if j = 2 then 0 else k := by
  rw [wallCoeff_def, Matrix.detRowAlternating_fin_two]
  obtain ⟨j, rfl⟩ := (ZMod.finEquiv 4).surjective j
  fin_cases j <;> simp +decide [hirzebruch]

/-- On `F_0 = ℙ¹ × ℙ¹`, the class `H = a D_0 + b D_1` has intersection degrees `(b, a, b, a)`. -/
theorem hirzebruch_zero_classDegree (a b : ℤ) (j : ZMod 4) :
    (hirzebruch 0).classDegree (Module.finrank_fin_fun ℤ)
        (a • (hirzebruch 0).rayDivisorClass 0 + b • (hirzebruch 0).rayDivisorClass 1) j =
      if j = 0 ∨ j = 2 then b else a := by
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    classDegree_rayDivisorClass, divisorDegree_apply, hirzebruch_wallCoeff, Finsupp.single_apply]
  obtain ⟨j, rfl⟩ := (ZMod.finEquiv 4).surjective j
  fin_cases j <;> simp +decide

/-- On `F_0 = ℙ¹ × ℙ¹`, the class `H = a D_0 + b D_1` has self-intersection `H · H = 2 a b`. -/
theorem hirzebruch_zero_classIntersectionForm_self (a b : ℤ) :
    (hirzebruch 0).classIntersectionForm (Module.finrank_fin_fun ℤ)
        (a • (hirzebruch 0).rayDivisorClass 0 + b • (hirzebruch 0).rayDivisorClass 1)
        (a • (hirzebruch 0).rayDivisorClass 0 + b • (hirzebruch 0).rayDivisorClass 1) =
      2 * a * b := by
  have h01 := (hirzebruch 0).classIntersectionForm_rayDivisorClass_succ (Module.finrank_fin_fun ℤ) 0
  have h10 := (hirzebruch 0).classIntersectionForm_rayDivisorClass_pred (Module.finrank_fin_fun ℤ) 1
  rw [vadd_eq_add, add_zero] at h01
  rw [vadd_eq_add, neg_add_cancel] at h10
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    classIntersectionForm_rayDivisorClass_self, hirzebruch_wallCoeff, h01, h10, neg_zero, ite_self]
  ring

end TauCeti.Toric.RayCycle
