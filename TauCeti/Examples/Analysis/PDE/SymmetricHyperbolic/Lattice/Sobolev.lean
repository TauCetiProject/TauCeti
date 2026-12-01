/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Sobolev
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Checks for the discrete Sobolev inequality

Checks of the discrete Sobolev inequality in one dimension with one component, for the unit state
`δ₀` at the origin:

* the right side `Σ_s ‖D₊^{1_s} δ₀‖²_h` is `h + 2/h`, while the left side `|δ₀ 0|²` is `1`;
* the difference terms are needed: no bound `|v 0|² ≤ C ‖v‖²_h` holds for all `h > 0`, since
  `‖δ₀‖²_h = h`.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

/-- The unit state at the origin of the one-dimensional lattice, with one component. -/
noncomputable def δ₀ : State 1 1 := Finsupp.single 0 fun _ ↦ 1

/-- The value of `δ₀` at the origin has squared length `1`. -/
theorem δ₀_dotProduct_self : δ₀ 0 ⬝ᵥ δ₀ 0 = 1 := by
  simp [δ₀, dotProduct]

/-- The discrete squared norm of `δ₀` is `h`. -/
theorem gridNormSq_δ₀ (h : ℝ) : gridNormSq h δ₀ = h := by
  rw [gridNormSq_eq_sum_of_subset h δ₀ Finsupp.support_single_subset]
  simp [δ₀, dotProduct]

/-- The discrete squared norm of the forward difference of `δ₀` is `2 / h`. -/
theorem gridNormSq_fwdQuot_δ₀ (h : ℝ) :
    gridNormSq h (fwdQuot h (Pi.single 0 1) δ₀) = 2 / h := by
  have hne : (0 : Fin 1 → ℤ) ≠ -Pi.single 0 1 := fun h0 ↦ by simpa using congrFun h0 0
  have hsub : (fwdQuot h (Pi.single 0 1) δ₀).support ⊆ {0, -Pi.single 0 1} := by
    intro k hk
    rw [Finsupp.mem_support_iff, fwdQuot_apply] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hk'
    push Not at hk'
    refine hk ?_
    have h1 : k + Pi.single 0 1 ≠ 0 := fun h0 ↦ hk'.right (eq_neg_of_add_eq_zero_left h0)
    simp [δ₀, Ne.symm hk'.left, Ne.symm h1]
  rw [gridNormSq_eq_sum_of_subset h _ hsub, Finset.sum_pair hne]
  simp only [pow_one, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, δ₀,
    fwdQuot_apply, zero_add, ne_eq, Pi.single_eq_zero_iff, one_ne_zero, not_false_eq_true,
    Finsupp.single_eq_of_ne, Finsupp.single_eq_same, zero_sub, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, mul_neg, mul_one, neg_mul, neg_neg, Finset.sum_const, Finset.card_singleton,
    one_smul, neg_add_cancel, hne.symm, sub_zero]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · field_simp
    ring

/-- The right side of the discrete Sobolev inequality for `δ₀` is `h + 2 / h`. -/
theorem sum_gridNormSq_fwdQuotPow_δ₀ (h : ℝ) :
    ∑ s : Finset (Fin 1), gridNormSq h (fwdQuotPow h (fun i ↦ if i ∈ s then 1 else 0) δ₀) =
      h + 2 / h := by
  have huniv : (Finset.univ : Finset (Fin 1)) = insert 0 ∅ := by decide
  have h0 : (fun i : Fin 1 ↦ if i ∈ (∅ : Finset (Fin 1)) then 1 else 0) = 0 := by
    funext i
    simp
  have h1 : (fun i : Fin 1 ↦ if i ∈ insert 0 (∅ : Finset (Fin 1)) then 1 else 0) =
      Pi.single 0 1 := by
    funext i
    rw [Subsingleton.elim i 0]
    simp
  rw [← Finset.powerset_univ, huniv, Finset.sum_powerset_insert (Finset.notMem_empty 0),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton, h0, h1, fwdQuotPow_zero,
    fwdQuotPow_single, gridNormSq_δ₀, gridNormSq_fwdQuot_δ₀]

/-- The difference terms are needed: no bound `|v 0|² ≤ C ‖v‖²_h` holds uniformly in `h > 0`. -/
theorem not_exists_forall_dotProduct_self_le_mul_gridNormSq :
    ¬ ∃ C : ℝ, ∀ h > 0, ∀ v : State 1 1, v 0 ⬝ᵥ v 0 ≤ C * gridNormSq h v := by
  rintro ⟨C, hC⟩
  have hpos : 0 < 2 * (|C| + 1) := by positivity
  have := hC (1 / (2 * (|C| + 1))) (by positivity) δ₀
  rw [δ₀_dotProduct_self, gridNormSq_δ₀, mul_one_div, le_div_iff₀ hpos] at this
  linarith [le_abs_self C]

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
