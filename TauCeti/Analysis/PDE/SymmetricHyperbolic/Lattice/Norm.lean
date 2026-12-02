/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Grid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The discrete norm on the lattice

For finitely supported states `State n N` on the integer lattice, with the pairing `gridPairing`,
this file adds the discrete squared norm `gridNormSq h v = hⁿ Σ_j v j ⬝ᵥ v j`, used for discrete
energy estimates, and the following elementary facts about it:

* shifts are isometries (`gridNormSq_shift`);
* the parallelogram identity (`gridNormSq_add_add_gridNormSq_sub`);
* the forward and backward difference quotients in any direction satisfy
  `‖D₊ v‖²_h ≤ (2 h⁻¹)² ‖v‖²_h` and `‖D₋ v‖²_h ≤ (2 h⁻¹)² ‖v‖²_h`
  (`gridNormSq_fwdQuot_le`, `gridNormSq_bwdQuot_le`), and the centered one satisfies
  `‖D₀ v‖²_h ≤ (h⁻¹)² ‖v‖²_h` (`gridNormSq_ctrQuot_le`).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-! ### The norm -/

/-- The discrete squared norm `‖v‖²_h = hⁿ Σ_j v j ⬝ᵥ v j` of a finitely supported state. -/
noncomputable def gridNormSq (h : ℝ) (v : State n N) : ℝ :=
  gridPairing h v v

/-- The squared norm is the pairing of a state with itself. -/
theorem gridNormSq_def (h : ℝ) (v : State n N) : gridNormSq h v = gridPairing h v v := by
  rw [gridNormSq]

/-- The squared norm sums over any finite set containing the support. -/
theorem gridNormSq_eq_sum_of_subset (h : ℝ) (v : State n N) {s : Finset (Fin n → ℤ)}
    (hs : v.support ⊆ s) : gridNormSq h v = h ^ n * ∑ j ∈ s, v j ⬝ᵥ v j := by
  rw [gridNormSq_def, gridPairing_eq_sum_of_subset h v v hs]

/-- The squared norm is nonnegative for a nonnegative mesh. -/
theorem gridNormSq_nonneg {h : ℝ} (hh : 0 ≤ h) (v : State n N) : 0 ≤ gridNormSq h v := by
  rw [gridNormSq_eq_sum_of_subset h v subset_rfl]
  exact mul_nonneg (pow_nonneg hh n) (Finset.sum_nonneg fun j _ ↦ dotProduct_self_nonneg (v j))

/-- For a nonnegative mesh, `hⁿ` times the squared value `v j ⬝ᵥ v j` at any lattice point is at
most the squared norm. -/
theorem pow_mul_dotProduct_self_le_gridNormSq {h : ℝ} (hh : 0 ≤ h) (v : State n N)
    (j : Fin n → ℤ) : h ^ n * (v j ⬝ᵥ v j) ≤ gridNormSq h v := by
  classical
  rw [gridNormSq_eq_sum_of_subset h v (Finset.subset_insert j v.support)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh n)
  exact Finset.single_le_sum (f := fun j ↦ v j ⬝ᵥ v j)
    (fun j _ ↦ dotProduct_self_nonneg (v j)) (Finset.mem_insert_self j _)

/-- The squared norm scales by the square of a scalar. -/
theorem gridNormSq_smul (h c : ℝ) (v : State n N) :
    gridNormSq h (c • v) = c ^ 2 * gridNormSq h v := by
  rw [gridNormSq_def, gridNormSq_def, Finsupp.coe_smul, gridPairing_smul_left,
    gridPairing_smul_right]
  ring

/-- Shifts are isometries for the discrete norm. -/
@[simp] theorem gridNormSq_shift (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    gridNormSq h (shift d v) = gridNormSq h v := by
  rw [gridNormSq_def, gridNormSq_def, gridPairing_shift_shift]

/-- The parallelogram identity for the discrete norm. -/
theorem gridNormSq_add_add_gridNormSq_sub (h : ℝ) (v w : State n N) :
    gridNormSq h (v + w) + gridNormSq h (v - w) = 2 * gridNormSq h v + 2 * gridNormSq h w := by
  simp only [gridNormSq_def, Finsupp.coe_add, Finsupp.coe_sub, gridPairing_add_left,
    gridPairing_add_right, gridPairing_sub_left, gridPairing_sub_right, gridPairing_comm h w v]
  ring

/-- The squared norm of a difference is at most twice the sum of the squared norms. -/
theorem gridNormSq_sub_le {h : ℝ} (hh : 0 ≤ h) (v w : State n N) :
    gridNormSq h (v - w) ≤ 2 * gridNormSq h v + 2 * gridNormSq h w := by
  linarith [gridNormSq_add_add_gridNormSq_sub h v w, gridNormSq_nonneg hh (v + w)]

/-- The forward difference quotient multiplies the discrete norm by at most `2 h⁻¹`:
`‖D₊ v‖²_h ≤ (2 h⁻¹)² ‖v‖²_h`. -/
theorem gridNormSq_fwdQuot_le {h : ℝ} (hh : 0 ≤ h) (d : Fin n → ℤ) (v : State n N) :
    gridNormSq h (fwdQuot h d v) ≤ (2 * h⁻¹) ^ 2 * gridNormSq h v := by
  rw [fwdQuot_eq_smul_sub, gridNormSq_smul]
  have := gridNormSq_sub_le hh (shift d v) v
  rw [gridNormSq_shift] at this
  nlinarith [sq_nonneg h⁻¹]

/-- The backward difference quotient multiplies the discrete norm by at most `2 h⁻¹`. -/
theorem gridNormSq_bwdQuot_le {h : ℝ} (hh : 0 ≤ h) (d : Fin n → ℤ) (v : State n N) :
    gridNormSq h (bwdQuot h d v) ≤ (2 * h⁻¹) ^ 2 * gridNormSq h v := by
  rw [bwdQuot_eq_smul_sub, gridNormSq_smul]
  have := gridNormSq_sub_le hh v (shift (-d) v)
  rw [gridNormSq_shift] at this
  nlinarith [sq_nonneg h⁻¹]

/-- The centered difference quotient multiplies the discrete norm by at most `h⁻¹`. -/
theorem gridNormSq_ctrQuot_le {h : ℝ} (hh : 0 ≤ h) (d : Fin n → ℤ) (v : State n N) :
    gridNormSq h (ctrQuot h d v) ≤ h⁻¹ ^ 2 * gridNormSq h v := by
  rw [ctrQuot_eq_smul_sub, gridNormSq_smul]
  have := gridNormSq_sub_le hh (shift d v) (shift (-d) v)
  rw [gridNormSq_shift, gridNormSq_shift] at this
  rw [mul_inv, mul_pow]
  nlinarith [sq_nonneg h⁻¹]

end TauCeti.SymmetricHyperbolic.LatticeGrid
