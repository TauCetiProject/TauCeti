/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.LatticeGrid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# The discrete norm, difference bounds and the matrix Leibniz rule on the lattice

For finitely supported states on the integer lattice (`TauCeti.SymmetricHyperbolic.LatticeGrid`)
this file adds the discrete squared norm `gridNormSq h v = hⁿ Σ_j v j ⬝ᵥ v j` and the elementary
facts of TauCetiRoadmap `SymmetricHyperbolicSystems` §3.1 about it:

* the pairing of two states is symmetric, and shifts are isometries (`gridNormSq_shift`);
* the parallelogram identity, and the bound `‖D₊ v‖²_h ≤ (2 h⁻¹)² ‖v‖²_h` for the forward,
  backward and centered difference quotients in any direction (`gridNormSq_fwdQuot_le`);
* shifts and difference quotients commute, `D₋ = D₊ τ⁻¹` and `D₀ = (D₊ + D₋) / 2`;
* the matrix Leibniz rule `D₊(a v)(j) = a(j + d) *ᵥ D₊ v (j) + (D₊ a)(j) *ᵥ v j` for the pointwise
  action `matMul a v` of a lattice matrix field (`fwdQuot_matMul_apply`);
* support: if `v` vanishes outside the box `|jᵢ| ≤ J`, the shift by `d` and the difference
  quotients in direction `d` vanish outside the box `|jᵢ| ≤ J + |dᵢ|`.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-! ### The pairing and the norm -/

/-- The pairing sums over any finite set of lattice points containing the support of the first
state. -/
theorem gridPairing_eq_sum_of_subset (h : ℝ) (v : State n N) (w : (Fin n → ℤ) → Fin N → ℝ)
    {s : Finset (Fin n → ℤ)} (hs : v.support ⊆ s) :
    gridPairing h v w = h ^ n * ∑ j ∈ s, v j ⬝ᵥ w j := by
  rw [gridPairing_def,
    Finsupp.sum_of_support_subset v hs (fun j a ↦ a ⬝ᵥ w j) fun j _ ↦ zero_dotProduct _]

/-- The pairing of two finitely supported states is symmetric. -/
theorem gridPairing_comm (h : ℝ) (v w : State n N) : gridPairing h v w = gridPairing h w v := by
  classical
  rw [gridPairing_eq_sum_of_subset h v w (Finset.subset_union_left (s₂ := w.support)),
    gridPairing_eq_sum_of_subset h w v (Finset.subset_union_right (s₁ := v.support))]
  simp only [dotProduct_comm (v _)]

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
  exact mul_nonneg (pow_nonneg hh n) (Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v j i))

/-- Each value of a state is bounded by the squared norm divided by `hⁿ`. -/
theorem pow_mul_dotProduct_self_le_gridNormSq {h : ℝ} (hh : 0 ≤ h) (v : State n N)
    (j : Fin n → ℤ) : h ^ n * (v j ⬝ᵥ v j) ≤ gridNormSq h v := by
  classical
  rw [gridNormSq_eq_sum_of_subset h v (Finset.subset_insert j v.support)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh n)
  exact Finset.single_le_sum (f := fun j ↦ v j ⬝ᵥ v j)
    (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v j i)) (Finset.mem_insert_self j _)

/-- The squared norm scales by the square of a scalar. -/
theorem gridNormSq_smul (h c : ℝ) (v : State n N) :
    gridNormSq h (c • v) = c ^ 2 * gridNormSq h v := by
  rw [gridNormSq_def, gridNormSq_def, Finsupp.coe_smul, gridPairing_smul_left,
    gridPairing_smul_right]
  ring

/-- Shifts are isometries for the discrete norm. -/
@[simp] theorem gridNormSq_shift (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    gridNormSq h (shift d v) = gridNormSq h v :=
  gridPairing_shift_shift h d v v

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

/-- The forward difference quotient as a scaled difference of states. -/
theorem fwdQuot_eq (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    fwdQuot h d v = h⁻¹ • (shift d v - v) := by
  ext j : 1
  simp

/-- The backward difference quotient as a scaled difference of states. -/
theorem bwdQuot_eq (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    bwdQuot h d v = h⁻¹ • (v - shift (-d) v) := by
  ext j : 1
  simp [sub_eq_add_neg]

/-- The centered difference quotient as a scaled difference of states. -/
theorem ctrQuot_eq (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    ctrQuot h d v = (2 * h)⁻¹ • (shift d v - shift (-d) v) := by
  ext j : 1
  simp [sub_eq_add_neg]

/-- The forward difference quotient multiplies the discrete norm by at most `2 h⁻¹`:
`‖D₊ v‖²_h ≤ (2 h⁻¹)² ‖v‖²_h`. -/
theorem gridNormSq_fwdQuot_le {h : ℝ} (hh : 0 ≤ h) (d : Fin n → ℤ) (v : State n N) :
    gridNormSq h (fwdQuot h d v) ≤ (2 * h⁻¹) ^ 2 * gridNormSq h v := by
  rw [fwdQuot_eq, gridNormSq_smul]
  have := gridNormSq_sub_le hh (shift d v) v
  rw [gridNormSq_shift] at this
  nlinarith [sq_nonneg h⁻¹]

/-- The backward difference quotient multiplies the discrete norm by at most `2 h⁻¹`. -/
theorem gridNormSq_bwdQuot_le {h : ℝ} (hh : 0 ≤ h) (d : Fin n → ℤ) (v : State n N) :
    gridNormSq h (bwdQuot h d v) ≤ (2 * h⁻¹) ^ 2 * gridNormSq h v := by
  rw [bwdQuot_eq, gridNormSq_smul]
  have := gridNormSq_sub_le hh v (shift (-d) v)
  rw [gridNormSq_shift] at this
  nlinarith [sq_nonneg h⁻¹]

/-- The centered difference quotient multiplies the discrete norm by at most `h⁻¹`. -/
theorem gridNormSq_ctrQuot_le {h : ℝ} (hh : 0 ≤ h) (d : Fin n → ℤ) (v : State n N) :
    gridNormSq h (ctrQuot h d v) ≤ h⁻¹ ^ 2 * gridNormSq h v := by
  rw [ctrQuot_eq, gridNormSq_smul]
  have := gridNormSq_sub_le hh (shift d v) (shift (-d) v)
  rw [gridNormSq_shift, gridNormSq_shift] at this
  rw [mul_inv, mul_pow]
  nlinarith [sq_nonneg h⁻¹]

/-! ### Shifts and difference quotients commute -/

/-- Composing shifts adds the translations. -/
theorem shift_shift (d d' : Fin n → ℤ) (v : State n N) :
    shift d (shift d' v) = shift (d + d') v := by
  ext j
  simp [add_assoc]

/-- Shifts commute. -/
theorem shift_comm (d d' : Fin n → ℤ) (v : State n N) :
    shift d (shift d' v) = shift d' (shift d v) := by
  rw [shift_shift, shift_shift, add_comm]

/-- Shifts commute with forward difference quotients. -/
theorem shift_fwdQuot (h : ℝ) (d d' : Fin n → ℤ) (v : State n N) :
    shift d (fwdQuot h d' v) = fwdQuot h d' (shift d v) := by
  ext j
  simp [add_right_comm j d d']

/-- Forward difference quotients in two directions commute. -/
theorem fwdQuot_comm (h : ℝ) (d d' : Fin n → ℤ) (v : State n N) :
    fwdQuot h d (fwdQuot h d' v) = fwdQuot h d' (fwdQuot h d v) := by
  ext j : 1
  simp only [fwdQuot_apply, add_right_comm j d d']
  module

/-- The backward difference quotient is the forward one after the opposite shift:
`D₋ = D₊ τ⁻¹`. -/
theorem bwdQuot_eq_fwdQuot_shift (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    bwdQuot h d v = fwdQuot h d (shift (-d) v) := by
  ext j
  simp [sub_eq_add_neg, add_assoc]

/-- The centered difference quotient is the average of the forward and backward ones. -/
theorem ctrQuot_eq_smul_add (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    ctrQuot h d v = (1 / 2 : ℝ) • (fwdQuot h d v + bwdQuot h d v) := by
  ext j : 1
  simp only [ctrQuot_apply, Finsupp.smul_apply, Finsupp.add_apply, fwdQuot_apply, bwdQuot_apply,
    mul_inv]
  module

/-! ### The matrix Leibniz rule -/

/-- The pointwise action `(a v)(j) = a j *ᵥ v j` of a lattice matrix field on a state. -/
noncomputable def matMul (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) :
    State n N :=
  Finsupp.onFinset v.support (fun j ↦ a j *ᵥ v j) fun j hj ↦ by
    rw [Finsupp.mem_support_iff]
    rintro h0
    exact hj (by rw [h0, mulVec_zero])

/-- Evaluation of the pointwise action of a matrix field. -/
@[simp] theorem matMul_apply (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N)
    (j : Fin n → ℤ) : matMul a v j = a j *ᵥ v j :=
  Finsupp.onFinset_apply

/-- **Matrix Leibniz rule**: `D₊(a v)(j) = a(j + d) *ᵥ D₊ v (j) + (D₊ a)(j) *ᵥ v j`, with the
first factor evaluated at the shifted point. -/
theorem fwdQuot_matMul_apply (h : ℝ) (d : Fin n → ℤ) (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (v : State n N) (j : Fin n → ℤ) :
    fwdQuot h d (matMul a v) j =
      a (j + d) *ᵥ fwdQuot h d v j + (h⁻¹ • (a (j + d) - a j)) *ᵥ v j := by
  simp only [fwdQuot_apply, matMul_apply, mulVec_smul, smul_mulVec, mulVec_sub, sub_mulVec]
  module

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
  intro j hj i
  rw [Finsupp.mem_support_iff, fwdQuot_apply] at hj
  by_cases h0 : v j = 0
  · rw [h0, sub_zero] at hj
    exact abs_le_of_mem_support_shift hv d j
      (Finsupp.mem_support_iff.2 (by rw [shift_apply]; exact right_ne_zero_of_smul hj)) i
  · exact (hv j (Finsupp.mem_support_iff.2 h0) i).trans (le_add_of_nonneg_right (abs_nonneg _))

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, its backward difference quotient in direction
`d` vanishes outside the box `|jᵢ| ≤ J + |dᵢ|`. -/
theorem abs_le_of_mem_support_bwdQuot {J : ℤ} {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (h : ℝ) (d : Fin n → ℤ) :
    ∀ j ∈ (bwdQuot h d v).support, ∀ i, |j i| ≤ J + |d i| := by
  intro j hj i
  rw [Finsupp.mem_support_iff, bwdQuot_apply] at hj
  by_cases h0 : v j = 0
  · rw [h0, zero_sub, smul_neg, neg_ne_zero] at hj
    have := abs_le_of_mem_support_shift hv (-d) j
      (Finsupp.mem_support_iff.2 (by
        rw [shift_apply, ← sub_eq_add_neg]; exact right_ne_zero_of_smul hj)) i
    rwa [Pi.neg_apply, abs_neg] at this
  · exact (hv j (Finsupp.mem_support_iff.2 h0) i).trans (le_add_of_nonneg_right (abs_nonneg _))

end TauCeti.SymmetricHyperbolic.LatticeGrid
