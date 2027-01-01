/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.IncompleteBeta
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.CharacteristicFunction
import TauCeti.Examples.Analysis.SpecialFunctions.IncompleteBeta.Neighbours

/-!
# Checks for the incomplete beta process

* At `ξ = ξ(1/3, 1/3) = e^{πi/3}` the incomplete beta process is the determinantal measure of the
  uniform weights `(1, 1, 1)`, because `|ξ| = |1 − ξ| = 1`. Its slope is `(1/3, 1/3)`, and the
  type-`1` lozenges at `(0, 0)` and `(0, 1)` both occur with probability `2/9 − √3/(6π)`, the
  determinant of `K_ξ`.
* At a slope `(1/2, t)` two adjacent type-`1` lozenges of a row both occur with probability
  `1/4 − 1/π² < 1/4`: they repel each other. The same value is the determinant of the discrete sine
  kernel `S_{1/2}`, with `S_{1/2}(0) = 1/2` and `S_{1/2}(±1) = 1/π`.
-/

public section

open Complex MeasureTheory TauCeti.IncompleteBetaNeighboursExample
open scoped Real

namespace TauCeti.Examples.LozengeIncompleteBetaProcess

/-- `0 < 1/3`, the coordinates of the slope `(1/3, 1/3)`. -/
private theorem third_pos : (0 : ℝ) < 1 / 3 := by norm_num

/-- `1/3 + 1/3 < 1`: the slope `(1/3, 1/3)` is interior. -/
private theorem third_add_third_lt : (1 / 3 : ℝ) + 1 / 3 < 1 := by norm_num

/-- **At `ξ = e^{πi/3}` the incomplete beta process is the uniform measure**: the determinantal
measure of the weights `(1, 1, 1)`. -/
theorem incompleteBetaProcess_third :
    incompleteBetaProcess (complexSlope (1 / 3) (1 / 3))
        (im_complexSlope_pos (by norm_num) (by norm_num) (by norm_num)) =
      lozengeLiquidMeasure (fun _ => 1) LozengeCharFun.isLiquidWeights_one_one_one :=
  incompleteBetaProcess_eq_lozengeLiquidMeasure _ _
    (by rw [norm_one_sub_complexSlope_third, mul_one]) (by rw [norm_complexSlope_third, mul_one])

-- At `ξ = e^{πi/3}` the slope is `(1/3, 1/3)`.
example : lozengeSlope (incompleteBetaProcess (complexSlope (1 / 3) (1 / 3))
    (im_complexSlope_pos third_pos third_pos third_add_third_lt)) = (1 / 3, 1 / 3) := by
  rw [lozengeSlope_incompleteBetaProcess, arg_complexSlope third_pos third_pos third_add_third_lt,
    arg_one_sub_complexSlope third_pos third_pos third_add_third_lt, neg_neg]
  ext <;> field_simp

/-- **Two vertically adjacent type-`1` lozenges at `ξ = e^{πi/3}`** both occur with probability
`2/9 − √3/(6π)`, computed from the incomplete beta kernel. -/
theorem incompleteBetaProcess_third_real_setOf_vertical_pair :
    (incompleteBetaProcess (complexSlope (1 / 3) (1 / 3))
        (im_complexSlope_pos (by norm_num) (by norm_num) (by norm_num)) :
      Measure (TriEdge → Bool)).real
        {ω | ω ⟨(0, 0), 0⟩ = true ∧ ω ⟨(0, 1), 0⟩ = true} = 2 / 9 - √3 / (6 * π) := by
  have hv : Function.Injective (![(0, 0), (0, 1)] : Fin 2 → ℤ × ℤ) := by
    simp [Function.Injective, Fin.forall_fin_two]
  have h := incompleteBetaProcess_real_setOf_forall_eq
    (im_complexSlope_pos third_pos third_pos third_add_third_lt) hv
  rw [det_incompleteBetaKernel_third] at h
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact_mod_cast h

/-- **Two adjacent type-`1` lozenges of a row at density `1/2`** both occur with probability
`1/4 − 1/π²`. -/
theorem incompleteBetaProcess_half_real_setOf_row_pair {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) :
    (incompleteBetaProcess (complexSlope (1 / 2) t)
        (im_complexSlope_pos (s := 1 / 2) (by norm_num) ht (by linarith)) :
      Measure (TriEdge → Bool)).real
        {ω | ω ⟨(0, 0), 0⟩ = true ∧ ω ⟨(1, 0), 0⟩ = true} = 1 / 4 - 1 / π ^ 2 := by
  have hv : Function.Injective (![(0, 0), (1, 0)] : Fin 2 → ℤ × ℤ) := by
    simp [Function.Injective, Fin.forall_fin_two]
  have h := incompleteBetaProcess_real_setOf_forall_eq
    (im_complexSlope_pos (s := 1 / 2) (by norm_num) ht (by linarith)) hv
  rw [det_incompleteBetaKernel_half_row ht ht'] at h
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact_mod_cast h

-- The same value is the determinant of the discrete sine kernel at density `1/2`, as in
-- `TauCeti.incompleteBetaProcess_real_setOf_forall_row`.
example : (Matrix.of fun i j : Fin 2 =>
    discreteSineKernel (1 / 2) ((![0, 1] : Fin 2 → ℤ) i - (![0, 1] : Fin 2 → ℤ) j)).det =
      1 / 4 - 1 / π ^ 2 := by
  have h : discreteSineKernel (1 / 2) 1 = 1 / π := by
    rw [discreteSineKernel_of_ne_zero _ one_ne_zero, Int.cast_one, mul_one, mul_one,
      mul_one_div, Real.sin_pi_div_two]
  have h' : discreteSineKernel (1 / 2) (-1) = 1 / π := by rw [discreteSineKernel_neg, h]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, zero_sub, sub_zero, discreteSineKernel_zero, h, h']
  ring

end TauCeti.Examples.LozengeIncompleteBetaProcess
