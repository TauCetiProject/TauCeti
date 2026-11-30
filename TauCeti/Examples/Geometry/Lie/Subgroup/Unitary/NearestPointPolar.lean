/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint.Polar
import Mathlib.Tactic.FinCases

/-!
# The nearest unitary matrix to a shear

The Check of TauCetiRoadmap `YangMillsConnectionsAndCaloricGauge` §1.2 for `G = U(2)` and the shear
`M_t = !![1, t; 0, 1]`: its nearest unitary matrix is
`π_G(M_t) = (4 + t²)^{-1/2} !![2, t; -t, 2]`, at squared distance `4 + t² - 2√(4 + t²)`, which is
less than `t² = ‖M_t - 1‖²` for `t ≠ 0`. So the Gram–Schmidt retraction, which sends `M_t` to `1`,
is not the nearest-point map.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace TauCeti.Examples.MatrixNearestPointPolar

/-- The shear `M_t = !![1, t; 0, 1]`. -/
def shear (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, (t : ℂ); 0, 1]

/-- The unitary matrix `(4 + t²)^{-1/2} !![2, t; -t, 2]`. -/
noncomputable def shearPolar (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (√(4 + t ^ 2))⁻¹ • !![(2 : ℂ), t; -t, 2]

private theorem sqrt_four_add_sq_pos (t : ℝ) : 0 < √(4 + t ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

private theorem sq_sqrt_four_add_sq (t : ℝ) : √(4 + t ^ 2) ^ 2 = 4 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `(4 + t²)^{-1/2} !![2, t; -t, 2]` is unitary. -/
theorem shearPolar_mem_unitaryGroup (t : ℝ) : shearPolar t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hs2 := sq_sqrt_four_add_sq t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearPolar, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
    field_simp <;> nlinarith [hs2]

/-- `!![2, t; t, t² + 2] = Bᴴ B` with `B = !![1, t; 1, 0; 0, √2]` injective, so it is positive
definite. -/
theorem posDef_two_t (t : ℝ) : (!![(2 : ℂ), t; t, t ^ 2 + 2]).PosDef := by
  set B : Matrix (Fin 3) (Fin 2) ℂ := !![1, (t : ℂ); 1, 0; 0, (√2 : ℝ)]
  have hB : !![(2 : ℂ), t; t, t ^ 2 + 2] = Bᴴ * B := by
    have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_succ, h2] <;> ring
  rw [hB]
  refine Matrix.PosDef.conjTranspose_mul_self B fun x y hxy ↦ ?_
  have hx0 : x 0 = y 0 := by
    simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 1
  have hx1 : x 1 = y 1 := by
    simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 2
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

/-- `(π_G(M_t))ᴴ M_t = (4 + t²)^{-1/2} !![2, t; t, t² + 2]` is positive definite. -/
theorem posDef_conjTranspose_shearPolar_mul_shear (t : ℝ) :
    ((shearPolar t)ᴴ * shear t).PosDef := by
  have h : (shearPolar t)ᴴ * shear t = (√(4 + t ^ 2))⁻¹ • !![(2 : ℂ), t; t, t ^ 2 + 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearPolar, shear, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> ring
  rw [h]
  exact (posDef_two_t t).smul (inv_pos.2 (sqrt_four_add_sq_pos t))

/-- **The nearest unitary matrix to a shear.** For `G = U(2)`,
`π_G(M_t) = (4 + t²)^{-1/2} !![2, t; -t, 2]`. -/
theorem matrixNearestPoint_shear (G : ClosedSubgroup (Matrix.unitaryGroup (Fin 2) ℂ))
    (hG : ∀ g, g ∈ G) (t : ℝ) : G.matrixNearestPoint (shear t) = shearPolar t :=
  G.matrixNearestPoint_eq_of_posDef hG (shearPolar_mem_unitaryGroup t)
    (posDef_conjTranspose_shearPolar_mul_shear t)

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
  have h4 : 2 < √(4 + t ^ 2) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (lt_add_of_pos_right _ (by positivity))
  linarith

end TauCeti.Examples.MatrixNearestPointPolar
