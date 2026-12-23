/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Control.StabilizingSolution
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Scalar examples of the stabilizing solution

With unit input and input weight, the system with state multiplier `2` and unit output
has a unique positive semidefinite solution `2 + √5`. Its gain makes the closed loop Schur
stable (`TauCeti.ScalarRegulator.isSchurStable_two_add_mul_lqrGain`). With zero output,
the zero solution leaves the closed loop unstable. Iteration from zero stays at zero,
while every positive start gives convergence to the other solution `3`.

With all four coefficients equal to one, the iterates decrease strictly from `10` and
increase strictly from `0` to the golden ratio.
-/

public section

open Matrix Filter Topology
open scoped NNReal goldenRatio

namespace TauCeti.ScalarRegulator

noncomputable section

/-- Value iteration for the scalar regulator with `A = [a]`, `C = [c]` and `B = R = [1]`. -/
private def step (a c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
  riccatiMap !![a]ᵀ !![1]ᵀ (!![c]ᵀ * !![c]) 1

private theorem step_apply (a c : ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) :
    step a c P = riccatiMap !![a]ᵀ !![1]ᵀ (!![c]ᵀ * !![c]) 1 P := rfl

private theorem lqrGain_scalar (a x : ℝ) :
    lqrGain !![a] !![1] 1 !![x] = !![-a * x / (1 + x)] := by
  simp [← Matrix.ext_iff, Fin.forall_fin_one, lqrGain_def, inv_subsingleton,
    Ring.inverse_eq_inv, Matrix.mul_apply, div_eq_mul_inv]
  ring

-- This formula also covers x = -1, where the matrix inverse is zero.
private theorem step_scalar (a c x : ℝ) :
    step a c !![x] = !![a ^ 2 * x * (1 - x / (1 + x)) + c ^ 2] := by
  rw [step_apply, riccatiMap_transpose_eq, lqrGain_scalar]
  simp [← Matrix.ext_iff, Matrix.mul_apply]
  ring

private theorem step_scalar_of_ne (a c x : ℝ) (hx : 1 + x ≠ 0) :
    step a c !![x] = !![a ^ 2 * x / (1 + x) + c ^ 2] := by
  rw [step_scalar]
  apply congrArg (fun y : ℝ => !![y])
  field_simp
  ring

private theorem isSchurDetectable_unit_output (a : ℝ) : IsSchurDetectable !![a] !![1] := by
  refine (isSchurDetectable_iff_exists_isSchurStable_add_mul ..).mpr ⟨!![-a], ?_⟩
  have h : !![a] + !![-a] * !![(1 : ℝ)] = 0 := by simp [← Matrix.ext_iff]
  rw [h, isSchurStable_iff_isTopologicallyNilpotent]
  exact IsTopologicallyNilpotent.zero

private theorem not_isSchurStable_two : ¬IsSchurStable !![(2 : ℝ)] := by
  have h : (!![(2 : ℝ)]).map (algebraMap ℝ ℂ) = diagonal (fun _ : Fin 1 => (2 : ℂ)) := by
    rw [diagonal_fin_one]
    simp [← Matrix.ext_iff]
  rw [isSchurStable_iff, h, spectrum_diagonal]
  norm_num

/-! ## The unstable system with unit output -/

private theorem step_two_one_eq_self_iff (x : ℝ) :
    step 2 1 !![x] = !![x] ↔ x ^ 2 - 4 * x - 1 = 0 := by
  by_cases hx : 1 + x = 0
  · norm_num [eq_neg_of_add_eq_zero_right hx, step_scalar]
  rw [step_scalar_of_ne _ _ _ hx]
  simp only [← Matrix.ext_iff, Fin.forall_fin_one, of_apply, cons_val_zero]
  rw [← eq_sub_iff_add_eq, div_eq_iff hx]
  constructor <;> intro h <;> linarith

private theorem positive_root :
    !![2 + Real.sqrt 5].PosSemidef ∧
      riccatiMap !![2]ᵀ !![1]ᵀ (!![1]ᵀ * !![1]) 1 !![2 + Real.sqrt 5] = !![2 + Real.sqrt 5] := by
  rw [← step_apply, step_two_one_eq_self_iff]
  refine ⟨?_, ?_⟩
  · simpa [← diagonal_vec1] using (show 0 ≤ 2 + Real.sqrt 5 by positivity)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

example : step 2 1 !![2 - Real.sqrt 5] = !![2 - Real.sqrt 5] ∧ 2 - Real.sqrt 5 < 0 := by
  rw [step_two_one_eq_self_iff]
  constructor
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  · rw [sub_neg, Real.lt_sqrt (by norm_num)]
    norm_num

-- The explicit solution supplies the stabilizability hypothesis for uniqueness.
example (P : Matrix (Fin 1) (Fin 1) ℝ) (hP : P.PosSemidef) (hfix : step 2 1 P = P) :
    P = !![2 + Real.sqrt 5] := by
  rw [step_apply] at hfix
  have hd := isSchurDetectable_unit_output 2
  have hs := PosDef.one.isSchurStabilizable_of_posSemidef_dare (B := !![1]) hd
    positive_root.1 positive_root.2
  exact (existsUnique_posSemidef_dare _ _ _ _ PosDef.one hs hd).unique ⟨hP, hfix⟩ positive_root

/-- For the scalar system with state multiplier `2` and unit input, output and input
weight, the gain at `2 + √5` makes the closed loop Schur stable. -/
theorem isSchurStable_two_add_mul_lqrGain :
    IsSchurStable (!![2] + !![1] * lqrGain !![2] !![1] 1 !![2 + Real.sqrt 5]) :=
  isSchurStable_add_mul_lqrGain _ _ _ _ PosDef.one
    (isSchurDetectable_unit_output 2) positive_root.1 positive_root.2

example : lqrGain !![2] !![1] 1 !![2 + Real.sqrt 5] =
      !![-2 * (2 + Real.sqrt 5) / (1 + (2 + Real.sqrt 5))] ∧
    !![2] + !![1] * lqrGain !![2] !![1] 1 !![2 + Real.sqrt 5] =
      !![2 / (1 + (2 + Real.sqrt 5))] ∧
    2 / (1 + (2 + Real.sqrt 5)) = (3 - Real.sqrt 5) / 2 := by
  rw [lqrGain_scalar]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [← Matrix.ext_iff, Fin.forall_fin_one, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_one, of_apply, cons_val_zero]
    field_simp
    ring
  · field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-! ## Removing the output destroys stability and uniqueness -/

private theorem step_two_zero (x : ℝ) (hx : 1 + x ≠ 0) :
    step 2 0 !![x] = !![4 * x / (1 + x)] := by
  norm_num [step_scalar_of_ne _ _ _ hx]

private theorem zero_root : step 2 0 !![0] = !![0] := by
  norm_num [step_two_zero 0 (by norm_num)]

example : !![(0 : ℝ)].PosSemidef ∧ step 2 0 !![0] = !![0] ∧
    !![(3 : ℝ)].PosSemidef ∧ step 2 0 !![3] = !![3] := by
  refine ⟨?_, zero_root, ?_, by norm_num [step_two_zero 3 (by norm_num)]⟩ <;>
    norm_num [← diagonal_vec1]

example : lqrGain !![2] !![1] 1 !![0] = !![0] ∧
    !![2] + !![1] * lqrGain !![2] !![1] 1 !![0] = !![2] ∧ ¬IsSchurStable !![(2 : ℝ)] := by
  refine ⟨?_, ?_, not_isSchurStable_two⟩ <;> norm_num [lqrGain_scalar]

example (j : ℕ) : (step 2 0)^[j] !![0] = !![0] :=
  Function.iterate_fixed zero_root j

-- Taking reciprocals turns the iteration into an affine contraction towards 1/3.
private theorem iterate_two_zero (s : ℝ) (hs : 0 < s) (j : ℕ) :
    (step 2 0)^[j] !![s] = !![(1 / 3 + (s⁻¹ - 1 / 3) * (1 / 4) ^ j)⁻¹] := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hq : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp : 0 < 1 / 3 + (s⁻¹ - 1 / 3) * (1 / 4) ^ j := by
      nlinarith [show 0 < s⁻¹ * (1 / 4) ^ j by positivity]
    rw [Function.iterate_succ_apply', ih, step_two_zero _ (by positivity), pow_succ]
    apply congrArg (fun x : ℝ => !![x])
    apply _root_.inv_injective
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    linear_combination (inv_mul_cancel₀ hp.ne') / 4

example (s : ℝ) (hs : 0 < s) :
    Tendsto (fun j => (step 2 0)^[j] !![s]) atTop (𝓝 !![3]) := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have h := ((hq.const_mul (s⁻¹ - 1 / 3)).const_add (1 / 3 : ℝ)).inv₀ (by norm_num)
  simp only [mul_zero, add_zero, one_div, inv_inv] at h
  simpa only [iterate_two_zero s hs, Function.comp_def, one_div] using
    (Continuous.tendsto (f := fun x : ℝ => !![x]) (by fun_prop) 3).comp h

/-! ## The unit system -/

private theorem step_one_one (x : ℝ) :
    step 1 1 !![x] = !![(2 * x + 1) / (x + 1)] := by
  by_cases hx : 1 + x = 0
  · norm_num [eq_neg_of_add_eq_zero_right hx, step_scalar]
  rw [step_scalar_of_ne _ _ _ hx]
  apply congrArg (fun y : ℝ => !![y])
  rw [add_comm x 1]
  field_simp
  ring

private theorem tendsto_goldenRatio (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun j => (step 1 1)^[j] !![s]) atTop (𝓝 !![φ]) := by
  have hp := Real.goldenRatio_pos
  have hfix : step 1 1 !![φ] = !![φ] := by
    rw [step_one_one]
    apply congrArg (fun x : ℝ => !![x])
    rw [div_eq_iff (by positivity)]
    linarith [Real.goldenRatio_sq]
  rw [step_apply] at hfix
  rw [funext (step_apply 1 1)]
  refine tendsto_riccatiMap_iterate _ _ _ _ PosDef.one
    (isSchurDetectable_unit_output 1) ?_ hfix ?_ <;>
    simp [← diagonal_vec1, hp.le, hs]

example : (step 1 1)^[0] !![10] = !![10] ∧ (step 1 1)^[1] !![10] = !![21 / 11] ∧
    (step 1 1)^[2] !![10] = !![53 / 32] := by
  norm_num [Function.iterate_succ_apply', step_one_one]

private def update (x : ℝ≥0) : ℝ≥0 := (2 * x + 1) / (x + 1)

private theorem update_apply (x : ℝ≥0) : update x = (2 * x + 1) / (x + 1) := rfl

private theorem strictMono_update : StrictMono update := by
  intro x y h
  rw [update_apply, update_apply, div_lt_div_iff₀ (by positivity) (by positivity)]
  linear_combination h

private theorem iterate_one_one (s : ℝ≥0) (j : ℕ) :
    (step 1 1)^[j] !![(s : ℝ)] 0 0 = ↑(update^[j] s) := by
  have h : Function.Semiconj (fun x : ℝ≥0 => !![(x : ℝ)]) update (step 1 1) := by
    intro x
    rw [step_one_one]
    simp [update_apply]
  rw [← h.iterate_right j s]
  simp

example : StrictAnti (fun j => (step 1 1)^[j] !![10] 0 0) ∧
    Tendsto (fun j => (step 1 1)^[j] !![10]) atTop (𝓝 !![φ]) := by
  refine ⟨?_, tendsto_goldenRatio _ (by norm_num)⟩
  intro i j hij
  have h := strictMono_update.strictAnti_iterate_of_map_lt
    (x := 10) (by norm_num [update_apply]) hij
  simpa only [← iterate_one_one, NNReal.coe_ofNat] using (NNReal.coe_lt_coe.mpr h)

example : StrictMono (fun j => (step 1 1)^[j] !![0] 0 0) ∧
    Tendsto (fun j => (step 1 1)^[j] !![0]) atTop (𝓝 !![φ]) := by
  refine ⟨?_, tendsto_goldenRatio _ le_rfl⟩
  intro i j hij
  have h := strictMono_update.strictMono_iterate_of_lt_map
    (x := 0) (by norm_num [update_apply]) hij
  simpa only [← iterate_one_one, NNReal.coe_zero] using (NNReal.coe_lt_coe.mpr h)

end

end TauCeti.ScalarRegulator
