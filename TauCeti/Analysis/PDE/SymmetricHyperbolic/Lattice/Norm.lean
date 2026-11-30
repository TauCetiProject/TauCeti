/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Grid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The discrete norm, difference bounds and the matrix Leibniz rule on the lattice

For finitely supported states `State n N` on the integer lattice, with the pairing `gridPairing`,
this file adds the discrete squared norm `gridNormSq h v = hⁿ Σ_j v j ⬝ᵥ v j`, used for discrete
energy estimates, and the following elementary facts about it and about difference quotients:

* shifts are isometries (`gridNormSq_shift`);
* the parallelogram identity, and the bound `‖D₊ v‖²_h ≤ (2 h⁻¹)² ‖v‖²_h` for the forward,
  backward and centered difference quotients in any direction (`gridNormSq_fwdQuot_le`);
* the matrix Leibniz rule `D₊(a v) = (τ a) (D₊ v) + (D₊ a) v` for the pointwise action
  `fieldMulVec a v` of a lattice matrix field, where `D₊ a = h⁻¹ • fwdDiff d a` and `τ a` is the
  translate of `a` (`fwdQuot_fieldMulVec`);
* support: if `v` vanishes outside the box `|jᵢ| ≤ J`, the shift by `d` and the difference
  quotients in direction `d` vanish outside the box `|jᵢ| ≤ J + |dᵢ|`.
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

/-! ### The matrix Leibniz rule -/

/-- The pointwise action `(a v)(j) = a j *ᵥ v j` of a lattice matrix field on states, as a linear
map. -/
noncomputable def fieldMulVec (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) :
    State n N →ₗ[ℝ] State n N where
  toFun v := Finsupp.onFinset v.support (fun j ↦ a j *ᵥ v j) fun j hj ↦ by
    rw [Finsupp.mem_support_iff]
    rintro h0
    exact hj (by rw [h0, mulVec_zero])
  map_add' v w := by
    ext j : 1
    simp [mulVec_add]
  map_smul' c v := by
    ext j : 1
    simp [mulVec_smul]

/-- Evaluation of the pointwise action of a matrix field. -/
@[simp] theorem fieldMulVec_apply (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N)
    (j : Fin n → ℤ) : fieldMulVec a v j = a j *ᵥ v j :=
  (rfl)

/-- Shifting the action of a matrix field translates the field and shifts the state. -/
@[simp] theorem shift_fieldMulVec (d : Fin n → ℤ) (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (v : State n N) : shift d (fieldMulVec a v) = fieldMulVec (translate d a) (shift d v) := by
  ext j : 1
  simp

/-- **Matrix Leibniz rule**: `D₊(a v) = (τ a) (D₊ v) + (D₊ a) v`, with the first factor the
translate of `a` and `D₊ a = h⁻¹ • fwdDiff d a`. -/
theorem fwdQuot_fieldMulVec (h : ℝ) (d : Fin n → ℤ)
    (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) :
    fwdQuot h d (fieldMulVec a v) =
      fieldMulVec (translate d a) (fwdQuot h d v) + fieldMulVec (h⁻¹ • fwdDiff d a) v := by
  ext j : 1
  simp only [fwdQuot_apply, fieldMulVec_apply, translate_apply, Finsupp.add_apply, Pi.smul_apply,
    fwdDiff, mulVec_smul, smul_mulVec, mulVec_sub, sub_mulVec]
  module

/-- **Matrix Leibniz rule** at a lattice point:
`D₊(a v)(j) = a(j + d) *ᵥ D₊ v (j) + (D₊ a)(j) *ᵥ v j`, with the first factor evaluated at the
shifted point. -/
theorem fwdQuot_fieldMulVec_apply (h : ℝ) (d : Fin n → ℤ)
    (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) (j : Fin n → ℤ) :
    fwdQuot h d (fieldMulVec a v) j =
      a (j + d) *ᵥ fwdQuot h d v j + (h⁻¹ • fwdDiff d a j) *ᵥ v j := by
  rw [fwdQuot_fieldMulVec, Finsupp.add_apply, fieldMulVec_apply, fieldMulVec_apply,
    translate_apply, Pi.smul_apply]

/-! ### Supports -/

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, its shift by `d` vanishes outside the box
`|jᵢ| ≤ J + |dᵢ|`. -/
theorem abs_le_of_mem_support_shift {J : ℤ} {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (d : Fin n → ℤ) :
    ∀ j ∈ (shift d v).support, ∀ i, |j i| ≤ J + |d i| := by
  intro j hj i
  rw [Finsupp.mem_support_iff, shift_apply] at hj
  have := hv (j + d) (Finsupp.mem_support_iff.2 hj) i
  have h2 := abs_sub (j i + d i) (d i)
  simp only [Pi.add_apply, add_sub_cancel_right] at this h2
  linarith

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, its forward difference quotient in direction `d`
vanishes outside the box `|jᵢ| ≤ J + |dᵢ|`. -/
theorem abs_le_of_mem_support_fwdQuot {J : ℤ} {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (h : ℝ) (d : Fin n → ℤ) :
    ∀ j ∈ (fwdQuot h d v).support, ∀ i, |j i| ≤ J + |d i| := by
  classical
  intro j hj i
  rw [fwdQuot_eq_smul_sub] at hj
  rcases Finset.mem_union.1 (Finsupp.support_sub (Finsupp.support_smul hj)) with hj | hj
  · exact abs_le_of_mem_support_shift hv d j hj i
  · exact (hv j hj i).trans (le_add_of_nonneg_right (abs_nonneg _))

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, its backward difference quotient in direction
`d` vanishes outside the box `|jᵢ| ≤ J + |dᵢ|`. -/
theorem abs_le_of_mem_support_bwdQuot {J : ℤ} {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (h : ℝ) (d : Fin n → ℤ) :
    ∀ j ∈ (bwdQuot h d v).support, ∀ i, |j i| ≤ J + |d i| := by
  classical
  intro j hj i
  rw [bwdQuot_eq_smul_sub] at hj
  rcases Finset.mem_union.1 (Finsupp.support_sub (Finsupp.support_smul hj)) with hj | hj
  · exact (hv j hj i).trans (le_add_of_nonneg_right (abs_nonneg _))
  · simpa using abs_le_of_mem_support_shift hv (-d) j hj i

end TauCeti.SymmetricHyperbolic.LatticeGrid
