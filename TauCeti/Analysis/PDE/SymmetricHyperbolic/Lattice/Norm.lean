/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Grid
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
  `‖D₀ v‖²_h ≤ (h⁻¹)² ‖v‖²_h` (`gridNormSq_ctrQuot_le`);
* a matrix field with `|b(j) ξ| ≤ M |ξ|` multiplies the norm by at most `M`
  (`gridNormSq_fieldMulVec_le`, `gridNorm_fieldMulVec_le`);
* a state vanishing outside the lattice box `|jᵢ| ≤ J` with `|v j|² ≤ M` has
  `‖v‖²_h ≤ (h (2J + 1))ⁿ M` (`gridNormSq_le_of_abs_le`).

The discrete norm `‖v‖_h = (hⁿ Σ_j v j ⬝ᵥ v j)^{1/2}` is the square root `gridNorm` of
`gridNormSq`. For a nonnegative mesh it satisfies the Cauchy–Schwarz inequality for
`gridPairing` (`gridPairing_sq_le`) and the triangle inequality (`gridNorm_add_le`, and
`gridNorm_sum_le` for finite sums), scales by `|c|` (`gridNorm_smul`) and is invariant under shifts
(`gridNorm_shift`). The centered quotient is bounded by the forward one, `‖D₀ v‖_h ≤ ‖D₊ v‖_h`
(`gridNorm_ctrQuot_le`).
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

/-- **Box bound.** For `h ≥ 0` and `J ≥ 0`, a state vanishing outside the lattice box `|jᵢ| ≤ J`
with `|v j|² ≤ M` everywhere has discrete squared norm at most `(h (2J + 1))ⁿ M`. -/
theorem gridNormSq_le_of_abs_le {h M : ℝ} (hh : 0 ≤ h) {J : ℤ} (hJ : 0 ≤ J) {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (hM : ∀ j, v j ⬝ᵥ v j ≤ M) :
    gridNormSq h v ≤ (h * (2 * J + 1)) ^ n * M := by
  have hcard : ((latticeBox n J).card : ℝ) = (2 * J + 1) ^ n := by
    rw [card_latticeBox, Nat.cast_pow, ← Int.cast_natCast,
      Int.natCast_toNat_eq_self.2 (by omega)]
    push_cast
    ring
  rw [gridNormSq_eq_sum_of_subset h v fun j hj ↦ mem_latticeBox.2 (hv j hj)]
  calc h ^ n * ∑ j ∈ latticeBox n J, v j ⬝ᵥ v j ≤ h ^ n * ((latticeBox n J).card * M) := by
        gcongr
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ hM j
    _ = (h * (2 * J + 1)) ^ n * M := by rw [hcard, mul_pow, mul_assoc]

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

/-- The squared norm of a matrix field applied to a state, under the bound `|b(j) ξ| ≤ M |ξ|`. -/
theorem gridNormSq_fieldMulVec_le {h M : ℝ} (hh : 0 ≤ h)
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hb : ∀ j (ξ : Fin N → ℝ), (b j *ᵥ ξ) ⬝ᵥ (b j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ)) (v : State n N) :
    gridNormSq h (fieldMulVec b v) ≤ M ^ 2 * gridNormSq h v := by
  rw [gridNormSq_eq_sum_of_subset h _ (support_fieldMulVec_subset b v),
    gridNormSq_eq_sum_of_subset h v subset_rfl]
  calc h ^ n * ∑ j ∈ v.support, fieldMulVec b v j ⬝ᵥ fieldMulVec b v j
      ≤ h ^ n * ∑ j ∈ v.support, M ^ 2 * (v j ⬝ᵥ v j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
          simpa only [fieldMulVec_apply] using hb j (v j)) (pow_nonneg hh n)
    _ = M ^ 2 * (h ^ n * ∑ j ∈ v.support, v j ⬝ᵥ v j) := by
        rw [← Finset.mul_sum]
        ring

/-! ### Cauchy–Schwarz and the norm -/

/-- **Cauchy–Schwarz** for the discrete pairing: `⟨v, w⟩_h² ≤ ‖v‖²_h ‖w‖²_h`. -/
theorem gridPairing_sq_le (h : ℝ) (v w : State n N) :
    gridPairing h v w ^ 2 ≤ gridNormSq h v * gridNormSq h w := by
  classical
  set s := v.support ∪ w.support
  have hv : v.support ⊆ s := Finset.subset_union_left
  have hw : w.support ⊆ s := Finset.subset_union_right
  rw [gridPairing_eq_sum_of_subset h v w hv, gridNormSq_eq_sum_of_subset h v hv,
    gridNormSq_eq_sum_of_subset h w hw]
  have key : (∑ j ∈ s, v j ⬝ᵥ w j) ^ 2 ≤
      (∑ j ∈ s, v j ⬝ᵥ v j) * ∑ j ∈ s, w j ⬝ᵥ w j := by
    simp only [dotProduct, ← Finset.sum_product']
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ Finset.univ)
      (fun p ↦ v p.1 p.2) (fun p ↦ w p.1 p.2)
  calc (h ^ n * ∑ j ∈ s, v j ⬝ᵥ w j) ^ 2 = (h ^ n) ^ 2 * (∑ j ∈ s, v j ⬝ᵥ w j) ^ 2 := by ring
    _ ≤ (h ^ n) ^ 2 * ((∑ j ∈ s, v j ⬝ᵥ v j) * ∑ j ∈ s, w j ⬝ᵥ w j) :=
      mul_le_mul_of_nonneg_left key (sq_nonneg _)
    _ = _ := by ring

/-- Expansion of the squared norm of a sum. -/
theorem gridNormSq_add (h : ℝ) (v w : State n N) :
    gridNormSq h (v + w) = gridNormSq h v + 2 * gridPairing h v w + gridNormSq h w := by
  simp only [gridNormSq_def, Finsupp.coe_add, gridPairing_add_left, gridPairing_add_right,
    gridPairing_comm h w v]
  ring

/-- The discrete norm `‖v‖_h = √(hⁿ Σ_j v j ⬝ᵥ v j)` of a finitely supported state. -/
noncomputable def gridNorm (h : ℝ) (v : State n N) : ℝ :=
  √(gridNormSq h v)

/-- The discrete norm is the square root of the squared norm. -/
theorem gridNorm_def (h : ℝ) (v : State n N) : gridNorm h v = √(gridNormSq h v) := by
  rw [gridNorm]

/-- The discrete norm is nonnegative. -/
theorem gridNorm_nonneg (h : ℝ) (v : State n N) : 0 ≤ gridNorm h v := by
  rw [gridNorm_def]
  exact Real.sqrt_nonneg _

/-- For a nonnegative mesh, the square of the discrete norm is the squared norm. -/
theorem sq_gridNorm {h : ℝ} (hh : 0 ≤ h) (v : State n N) : gridNorm h v ^ 2 = gridNormSq h v := by
  rw [gridNorm_def, Real.sq_sqrt (gridNormSq_nonneg hh v)]

/-- For a nonnegative mesh, the pairing is at most the product of the norms. -/
theorem gridPairing_le_gridNorm_mul {h : ℝ} (hh : 0 ≤ h) (v w : State n N) :
    gridPairing h v w ≤ gridNorm h v * gridNorm h w := by
  rw [gridNorm_def, gridNorm_def, ← Real.sqrt_mul (gridNormSq_nonneg hh v)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (gridPairing_sq_le h v w))

/-- A bound on the squared norm by a square gives a bound on the norm. -/
theorem gridNorm_le_of_gridNormSq_le {h c : ℝ} {v : State n N} (hc : 0 ≤ c)
    (hv : gridNormSq h v ≤ c ^ 2) : gridNorm h v ≤ c := by
  rw [gridNorm_def]
  exact (Real.sqrt_le_left hc).2 hv

/-- **Triangle inequality** for the discrete norm. -/
theorem gridNorm_add_le {h : ℝ} (hh : 0 ≤ h) (v w : State n N) :
    gridNorm h (v + w) ≤ gridNorm h v + gridNorm h w := by
  refine gridNorm_le_of_gridNormSq_le (add_nonneg (gridNorm_nonneg h v) (gridNorm_nonneg h w)) ?_
  rw [gridNormSq_add, add_sq, sq_gridNorm hh, sq_gridNorm hh]
  linarith [gridPairing_le_gridNorm_mul hh v w]

/-- The discrete norm scales by the absolute value of a scalar. -/
theorem gridNorm_smul (h c : ℝ) (v : State n N) : gridNorm h (c • v) = |c| * gridNorm h v := by
  rw [gridNorm_def, gridNorm_def, gridNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- The zero state has norm zero. -/
@[simp] theorem gridNorm_zero (h : ℝ) : gridNorm h (0 : State n N) = 0 := by
  simpa using gridNorm_smul h 0 (0 : State n N)

/-- The discrete norm of a negative. -/
@[simp] theorem gridNorm_neg (h : ℝ) (v : State n N) : gridNorm h (-v) = gridNorm h v := by
  rw [← neg_one_smul ℝ v, gridNorm_smul, abs_neg, abs_one, one_mul]

/-- The discrete norm of a difference is at most the sum of the norms. -/
theorem gridNorm_sub_le {h : ℝ} (hh : 0 ≤ h) (v w : State n N) :
    gridNorm h (v - w) ≤ gridNorm h v + gridNorm h w := by
  simpa only [sub_eq_add_neg, gridNorm_neg] using gridNorm_add_le hh v (-w)

/-- **Triangle inequality** for a finite sum in the discrete norm. -/
theorem gridNorm_sum_le {h : ℝ} (hh : 0 ≤ h) {ι : Type*} (s : Finset ι) (f : ι → State n N) :
    gridNorm h (∑ x ∈ s, f x) ≤ ∑ x ∈ s, gridNorm h (f x) :=
  Finset.le_sum_of_subadditive (gridNorm h) (gridNorm_zero h).le (gridNorm_add_le hh) s f

/-- Shifts are isometries for the discrete norm. -/
@[simp] theorem gridNorm_shift (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    gridNorm h (shift d v) = gridNorm h v := by
  rw [gridNorm_def, gridNorm_def, gridNormSq_shift]

/-- The centred difference quotient is bounded in the discrete norm by the forward one:
`‖D₀ w‖_h ≤ ‖D₊ w‖_h`. -/
theorem gridNorm_ctrQuot_le {h : ℝ} (hh : 0 ≤ h) (d : Fin n → ℤ) (w : State n N) :
    gridNorm h (ctrQuot h d w) ≤ gridNorm h (fwdQuot h d w) := by
  rw [ctrQuot_eq_smul_add, gridNorm_smul, bwdQuot_eq_fwdQuot_shift_neg, ← shift_fwdQuot]
  have := gridNorm_add_le hh (fwdQuot h d w) (shift (-d) (fwdQuot h d w))
  rw [gridNorm_shift] at this
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- A matrix field with `|b(j) ξ| ≤ M |ξ|` multiplies the discrete norm by at most `M`. -/
theorem gridNorm_fieldMulVec_le {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hb : ∀ j (ξ : Fin N → ℝ), (b j *ᵥ ξ) ⬝ᵥ (b j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ)) (v : State n N) :
    gridNorm h (fieldMulVec b v) ≤ M * gridNorm h v := by
  refine gridNorm_le_of_gridNormSq_le (mul_nonneg hM (gridNorm_nonneg h v)) ?_
  rw [mul_pow, sq_gridNorm hh]
  exact gridNormSq_fieldMulVec_le hh hb v

end TauCeti.SymmetricHyperbolic.LatticeGrid
