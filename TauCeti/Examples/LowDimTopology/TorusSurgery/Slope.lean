/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.TorusSurgery.Slope
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Module.Primitive.Pi

/-!
# Examples of slopes of torus surgeries

* The slope is read off the first column, not the first row: `1 + 5 E₀₁` has first row `(1, 5, 0)`
  and trivial slope, while `1 + 5 E₁₀` has first row `(1, 0, 0)` and slope `± (1, 5, 0)`, which is
  not trivial although its multiplicity is one.
* `(2, 3, 0)` is primitive and is the first column of a matrix of determinant one, while `(2, 4, 0)`
  is not primitive.
* The meridian stabilizer contains `diag(-1, 1, 1)`, of determinant `-1`.
-/

open Matrix

namespace TauCeti.TorusSurgerySlope.Examples

/-- The first row of `1 + 5 E₀₁` is `(1, 5, 0)`. -/
example : (transvectionUnit (zero_ne_one : (0 : Fin 3) ≠ 1) (5 : ℤ)).val 0 = ![1, 5, 0] := by
  ext j
  fin_cases j <;> simp [coe_transvectionUnit_eq_one_add_single]

/-- The slope of `1 + 5 E₀₁` is trivial. -/
example : surgerySlope (transvectionUnit (zero_ne_one : (0 : Fin 3) ≠ 1) 5) =
    Slope.mk meridianVec isPrimitive_meridianVec := by
  simp [mem_meridianStabilizer_iff_apply, coe_transvectionUnit_eq_one_add_single]

/-- The first row of `1 + 5 E₁₀` is `(1, 0, 0)`. -/
example : (transvectionUnit (one_ne_zero : (1 : Fin 3) ≠ 0) (5 : ℤ)).val 0 = ![1, 0, 0] := by
  ext j
  fin_cases j <;> simp [coe_transvectionUnit_eq_one_add_single]

/-- The vector `(1, 5, 0)` is primitive. -/
example : IsPrimitive ![(1 : ℤ), 5, 0] :=
  isPrimitive_pi_iff_gcd_eq_one.mpr (by decide)

/-- The slope of `1 + 5 E₁₀` is `± (1, 5, 0)`. -/
example (h : IsPrimitive ![(1 : ℤ), 5, 0]) :
    surgerySlope (transvectionUnit (one_ne_zero : (1 : Fin 3) ≠ 0) 5) = Slope.mk _ h := by
  rw [surgerySlope_def]
  refine Slope.mk_eq_mk _ _ (.inl (funext fun i ↦ ?_))
  fin_cases i <;> simp [coe_transvectionUnit_eq_one_add_single]

/-- The slope of `1 + 5 E₁₀` is not trivial. -/
example : surgerySlope (transvectionUnit (one_ne_zero : (1 : Fin 3) ≠ 0) 5) ≠
    Slope.mk meridianVec isPrimitive_meridianVec := by
  simp [mem_meridianStabilizer_iff_apply, coe_transvectionUnit_eq_one_add_single]

/-- The slope of `1 + 5 E₁₀` has multiplicity one. -/
example : (surgerySlope (transvectionUnit (one_ne_zero : (1 : Fin 3) ≠ 0) 5)).multiplicity = 1 := by
  simp [coe_transvectionUnit_eq_one_add_single]

/-- The vector `(2, 3, 0)` is primitive. -/
example : IsPrimitive ![(2 : ℤ), 3, 0] :=
  isPrimitive_pi_iff_gcd_eq_one.mpr (by decide)

/-- The vector `(2, 3, 0)` is the first column of a matrix of determinant one. -/
example (h : IsPrimitive ![(2 : ℤ), 3, 0]) :
    ∃ A : SpecialLinearGroup (Fin 3) ℤ, A.val = !![2, 1, 0; 3, 2, 0; 0, 0, 1] ∧
      surgerySlope A = Slope.mk _ h := by
  obtain ⟨A, hA⟩ : ∃ A : SpecialLinearGroup (Fin 3) ℤ, A.val = !![2, 1, 0; 3, 2, 0; 0, 0, 1] :=
    ⟨⟨_, by simp [det_fin_three]⟩, rfl⟩
  refine ⟨A, hA, ?_⟩
  rw [surgerySlope_def]
  refine Slope.mk_eq_mk _ _ (.inl ?_)
  rw [SpecialLinearGroup.coe_GL_coe_matrix, hA]
  ext i
  fin_cases i <;> simp

/-- The vector `(2, 4, 0)` is not primitive. -/
example : ¬ IsPrimitive ![(2 : ℤ), 4, 0] := by
  rw [isPrimitive_pi_iff_gcd_eq_one]
  decide

/-- The meridian stabilizer contains a matrix of determinant `-1`. -/
example : GeneralLinearGroup.diagonal ![-1, 1, 1] ∈ meridianStabilizer ∧
    GeneralLinearGroup.det (GeneralLinearGroup.diagonal ![(-1 : ℤˣ), 1, 1]) = -1 := by
  refine ⟨by simp [mem_meridianStabilizer_iff_apply], Units.ext ?_⟩
  simp [Fin.prod_univ_succ]

end TauCeti.TorusSurgerySlope.Examples
