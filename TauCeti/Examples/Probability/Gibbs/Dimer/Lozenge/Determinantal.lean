/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Determinantal
public import TauCeti.Combinatorics.Tiling.Lozenge.SineWeights
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.CharacteristicFunction
import TauCeti.Examples.Combinatorics.Tiling.Lozenge.KernelAngles
import TauCeti.Examples.Combinatorics.Tiling.Lozenge.SineWeights

/-!
# Checks for the determinantal Gibbs measure of liquid weights

* For uniform weights `w = (1, 1, 1)` the slope of `μ^w` is `(1/3, 1/3)`.
* For uniform weights the type-1 lozenges (direction `0`) at `(0, 0)` and `(0, 1)` both occur with
  probability
  `det [[G(0,−1), G(0,−2)], [G(0,0), G(0,−1)]] = 2/9 − √3 / (6π)`.
* For one lozenge the formula gives the densities `θ_k / π`, which sum to `1`.
* Two different lozenges sharing a face never both occur: the determinant has two equal rows or two
  equal columns.
* At the slope `(1/3, 1/3)` the sine weights are `√3/2` times the uniform weights, and they have the
  same determinantal measure as the uniform weights.
-/

public section

open MeasureTheory
open scoped Real

namespace TauCeti.Examples.LozengeDeterminantal

/-- **The slope of the uniform measure is `(1/3, 1/3)`.** -/
theorem lozengeSlope_lozengeLiquidMeasure_one :
    lozengeSlope (lozengeLiquidMeasure (fun _ => 1) LozengeCharFun.isLiquidWeights_one_one_one) =
      (1 / 3, 1 / 3) := by
  rw [lozengeSlope_lozengeLiquidMeasure, LozengeKernelAngles.lozengeTriangleAngle_one_one_one]
  have := Real.pi_ne_zero
  ext <;> field_simp

/-- **Two vertically adjacent type-1 lozenges.** Under the uniform measure the edges `⟨(0, 0), 0⟩`
and `⟨(0, 1), 0⟩` both occur with probability `2/9 − √3 / (6π)`. -/
theorem lozengeLiquidMeasure_one_real_setOf_vertical_pair :
    (lozengeLiquidMeasure (fun _ => 1) LozengeCharFun.isLiquidWeights_one_one_one :
      Measure (TriEdge → Bool)).real
        {ω | ω ⟨(0, 0), 0⟩ = true ∧ ω ⟨(0, 1), 0⟩ = true} = 2 / 9 - √3 / (6 * π) := by
  have he : Function.Injective ![(⟨(0, 0), 0⟩ : TriEdge), ⟨(0, 1), 0⟩] := by
    simp [Function.Injective, Fin.forall_fin_two]
  have h := lozengeLiquidMeasure_real_setOf_forall_eq (w := fun _ => 1)
    LozengeCharFun.isLiquidWeights_one_one_one he
  simp only [Fin.forall_fin_two, Fin.prod_univ_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, TriEdge.blackFace_mk, TriEdge.whiteFace_mk,
    ↓reduceIte, zero_ne_one, Prod.mk_sub_mk, Int.reduceSub, Int.reduceNeg, Complex.ofReal_one,
    one_mul] at h
  rw [LozengeKernelAngles.lozengeKernel_one_one_one_zero_neg_one,
    LozengeKernelAngles.lozengeKernel_one_one_one_zero_neg_two, ← Prod.zero_eq_mk,
    LozengeKernelAngles.lozengeKernel_one_one_one_zero] at h
  have h' : (1 / 3 * (1 / 3) - (((√3 / (2 * π) : ℝ) : ℂ) - 1 / 3) * (1 / 3)) =
      ((2 / 9 - √3 / (6 * π) : ℝ) : ℂ) := by
    push_cast
    ring
  exact_mod_cast h.trans h'

/-- **The densities of the three types of lozenges sum to `1`**, as do the angles `θ_k` divided by
`π`. -/
theorem sum_lozengeEdgeDensity_lozengeLiquidMeasure {w : Fin 3 → ℝ}
    (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    ∑ k, lozengeEdgeDensity (lozengeLiquidMeasure w hw) k = 1 := by
  rw [Fin.sum_univ_three, lozengeEdgeDensity_lozengeLiquidMeasure_zero,
    lozengeEdgeDensity_lozengeLiquidMeasure_one, lozengeEdgeDensity_lozengeLiquidMeasure_two,
    ← add_div, ← add_div, lozengeTriangleAngle_add_add_eq_pi hw.pos_fst hw.pos_snd hw.pos_thd,
    div_self Real.pi_ne_zero]

/-- **Two different lozenges sharing a face have probability `0`** of occurring together: the
determinant has two equal columns if they share their white face, and two equal rows if they share
their black face. -/
theorem lozengeLiquidMeasure_real_setOf_and_eq_zero {w : Fin 3 → ℝ}
    (hw : IsLiquidWeights (w 0) (w 1) (w 2)) {e e' : TriEdge} (hne : e ≠ e')
    (h : e.whiteFace = e'.whiteFace ∨ e.blackFace = e'.blackFace) :
    (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real
      {ω | ω e = true ∧ ω e' = true} = 0 := by
  have he : Function.Injective ![e, e'] := by
    simpa [Function.Injective, Fin.forall_fin_two, eq_comm] using hne
  have h' := lozengeLiquidMeasure_real_setOf_forall_eq_re hw he
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h'
  rw [h', mul_eq_zero]
  right
  rcases h with h | h
  · exact Matrix.det_zero_of_column_eq zero_ne_one fun i => by simp [h]
  · exact Matrix.det_zero_of_row_eq zero_ne_one (by ext j; simp [h])

/-- The determinantal measure of the sine weights of `(1/3, 1/3)` is that of the uniform
weights. -/
theorem lozengeLiquidMeasure_lozengeSineWeights_third_third
    (h : IsLiquidWeights (lozengeSineWeights (1 / 3) (1 / 3) 0)
      (lozengeSineWeights (1 / 3) (1 / 3) 1) (lozengeSineWeights (1 / 3) (1 / 3) 2)) :
    lozengeLiquidMeasure (lozengeSineWeights (1 / 3) (1 / 3)) h =
      lozengeLiquidMeasure (fun _ => 1) LozengeCharFun.isLiquidWeights_one_one_one := by
  refine Eq.trans ?_ (lozengeLiquidMeasure_const_mul (w := fun _ => 1)
    LozengeCharFun.isLiquidWeights_one_one_one (c := √3 / 2) (by positivity))
  congr 1
  rw [LozengeSineWeights.lozengeSineWeights_third_third]
  simp only [mul_one]

end TauCeti.Examples.LozengeDeterminantal
