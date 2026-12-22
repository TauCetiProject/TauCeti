/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint.Polar
import TauCeti.Analysis.Matrix.Polar.FinTwo
import Mathlib.Tactic.FinCases

/-!
# The nearest unitary matrix to a shear

For `G = U(2)` and the shear `M_t = !![1, t; 0, 1]`, the nearest unitary matrix to `M_t` is
`π_G(M_t) = (4 + t²)^{-1/2} !![2, t; -t, 2]`, at squared distance `4 + t² - 2√(4 + t²)`, which is
less than `t² = ‖M_t - 1‖²` for `t ≠ 0`. So the Gram–Schmidt retraction, which sends `M_t` to `1`,
is not the nearest-point map.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace TauCeti.Examples.MatrixNearestPointPolar

/-- The shear `M_t = !![1, t; 0, 1]`. -/
def shear (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, (t : ℂ); 0, 1]

/-- The matrix `(4 + t²)^{-1/2} !![2, t; -t, 2]`, which is unitary. -/
noncomputable def shearPolar (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (√(4 + t ^ 2))⁻¹ • !![(2 : ℂ), t; -t, 2]

private theorem sq_sqrt_four_add_sq (t : ℝ) : √(4 + t ^ 2) ^ 2 = 4 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The shear `M_t` as an element of `SL(2, ℂ)`. -/
private def shearSL (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨shear t, by simp [shear, Matrix.det_fin_two]⟩

private theorem coe_shearSL (t : ℝ) : (shearSL t : Matrix (Fin 2) (Fin 2) ℂ) = shear t :=
  rfl

/-- **The nearest unitary matrix to a shear.** For `G = U(2)`,
`π_G(M_t) = (4 + t²)^{-1/2} !![2, t; -t, 2]`. -/
theorem matrixNearestPoint_shear (G : ClosedSubgroup (Matrix.unitaryGroup (Fin 2) ℂ))
    (hG : ∀ g, g ∈ G) (t : ℝ) : G.matrixNearestPoint (shear t) = shearPolar t := by
  -- `π_G(M_t)` is the polar factor of `M_t ∈ SL(2)`, namely
  -- `(M_t + (M_t⁻¹)ᴴ) / √(tr (M_t M_tᴴ) + 2)`.
  have h := G.matrixNearestPoint_eq_polarUnitary (Matrix.SpecialLinearGroup.toGL (shearSL t)) (hG _)
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_shearSL,
    ← Matrix.SpecialLinearGroup.coe_polarRetraction_apply,
    Matrix.SpecialLinearGroup.coe_polarRetraction_fin_two, Matrix.SpecialLinearGroup.coe_inv,
    coe_shearSL] at h
  have htr : RCLike.re (shear t * star (shear t)).trace + 2 = 4 + t ^ 2 := by
    rw [shear, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
    simp [Fin.sum_univ_two]
    ring
  rw [h, htr, shearPolar, shear, Matrix.adjugate_fin_two_of]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The squared distance from `M_t` to `U(2)` is `4 + t² - 2√(4 + t²)`. -/
theorem norm_shear_sub_shearPolar_sq (t : ℝ) :
    ‖shear t - shearPolar t‖ ^ 2 = 4 + t ^ 2 - 2 * √(4 + t ^ 2) := by
  have hs2 := sq_sqrt_four_add_sq t
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp [shear, shearPolar, Fin.sum_univ_two, Complex.normSq_apply]
  field_simp
  nlinarith [hs2]

/-- The squared distance from `M_t` to `1` is `t²`. -/
theorem norm_shear_sub_one_sq (t : ℝ) : ‖shear t - 1‖ ^ 2 = t ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp [shear, Fin.sum_univ_two, Complex.normSq_apply, Matrix.one_apply]
  ring

/-- For `t ≠ 0`, `M_t` is strictly closer to `π_G(M_t)` than to `1`. -/
theorem norm_shear_sub_shearPolar_sq_lt (t : ℝ) (ht : t ≠ 0) :
    ‖shear t - shearPolar t‖ ^ 2 < ‖shear t - 1‖ ^ 2 := by
  rw [norm_shear_sub_shearPolar_sq, norm_shear_sub_one_sq]
  have h4 : 2 < √(4 + t ^ 2) :=
    (Real.lt_sqrt (by norm_num)).2 (by nlinarith [sq_pos_of_ne_zero ht])
  linarith

end TauCeti.Examples.MatrixNearestPointPolar
