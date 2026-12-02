/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The discrete norm

The discrete norm `‖v‖_h = (hⁿ Σ_j v j ⬝ᵥ v j)^{1/2}` of a finitely supported lattice state is the
square root of `gridNormSq`. For a nonnegative mesh it satisfies the Cauchy–Schwarz inequality
for `gridPairing` (`gridPairing_sq_le`) and the triangle inequality (`gridNorm_add_le`), scales
by `|c|` (`gridNorm_smul`) and is invariant under shifts (`gridNorm_shift`).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- **Cauchy–Schwarz** for the discrete pairing: `⟨v, w⟩_h² ≤ ‖v‖²_h ‖w‖²_h`. -/
theorem gridPairing_sq_le (h : ℝ) (v w : State n N) :
    gridPairing h v w ^ 2 ≤ gridNormSq h v * gridNormSq h w := by
  classical
  set s := v.support ∪ w.support
  rw [gridPairing_eq_sum_of_subset h v w (Finset.subset_union_left (s₂ := w.support)),
    gridNormSq_eq_sum_of_subset h v (Finset.subset_union_left (s₂ := w.support)),
    gridNormSq_eq_sum_of_subset h w (Finset.subset_union_right (s₁ := v.support))]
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

/-- Shifts are isometries for the discrete norm. -/
@[simp] theorem gridNorm_shift (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    gridNorm h (shift d v) = gridNorm h v := by
  rw [gridNorm_def, gridNorm_def, gridNormSq_shift]

end TauCeti.SymmetricHyperbolic.LatticeGrid
