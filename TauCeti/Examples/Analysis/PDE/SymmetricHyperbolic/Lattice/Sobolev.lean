/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Sobolev
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Checks for the discrete Sobolev inequality

Checks of the discrete Sobolev inequality with one component, for the unit state `δ₀` at the
origin:

* in one dimension the right side `Σ_s ‖D₊^{1_s} δ₀‖²_h` is `h + 2/h`, while the left side
  `|δ₀ 0|²` is `1`;
* the difference terms are needed: no bound `|v 0|² ≤ C ‖v‖²_h` holds for all `h > 0`, since
  `‖δ₀‖²_h = h`;
* in two dimensions the right side is `h² + 2h² (2/h²) + h² (4/h⁴) = h² + 4 + 4/h²`
  (`sum_gridNormSq_fwdQuotPow_deltaTwo`), at least the left side `1`
  (`deltaTwo_dotProduct_self_le_sum`).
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
  suffices h * (h⁻¹ * h⁻¹ + h⁻¹ * h⁻¹) = 2 / h by simpa [δ₀, dotProduct, hne.symm]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · field_simp
    ring

/-- The right side of the discrete Sobolev inequality for `δ₀` is `h + 2 / h`. -/
theorem sum_gridNormSq_fwdQuotPow_δ₀ (h : ℝ) :
    ∑ s : Finset (Fin 1), gridNormSq h (fwdQuotPow h (indicatorIdx s) δ₀) = h + 2 / h := by
  have huniv : (Finset.univ : Finset (Fin 1)) = insert 0 ∅ := by decide
  rw [← Finset.powerset_univ, huniv, Finset.sum_powerset_insert (Finset.notMem_empty 0),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton,
    indicatorIdx_insert (Finset.notMem_empty 0), indicatorIdx_empty, zero_add,
    fwdQuotPow_zero_apply, fwdQuotPow_single_apply, gridNormSq_δ₀, gridNormSq_fwdQuot_δ₀]

/-- The difference terms are needed: no bound `|v 0|² ≤ C ‖v‖²_h` holds uniformly in `h > 0`. -/
theorem not_exists_forall_dotProduct_self_le_mul_gridNormSq :
    ¬ ∃ C : ℝ, ∀ h > 0, ∀ v : State 1 1, v 0 ⬝ᵥ v 0 ≤ C * gridNormSq h v := by
  rintro ⟨C, hC⟩
  have hpos : 0 < 2 * (|C| + 1) := by positivity
  have := hC (1 / (2 * (|C| + 1))) (by positivity) δ₀
  rw [δ₀_dotProduct_self, gridNormSq_δ₀, mul_one_div, le_div_iff₀ hpos] at this
  linarith [le_abs_self C]

/-! ### Two dimensions -/

/-- The unit state at the origin of the two-dimensional lattice, with one component. -/
noncomputable def deltaTwo : State 2 1 := Finsupp.single 0 fun _ ↦ 1

/-- The first coordinate direction of the two-dimensional lattice. -/
private abbrev e₀ : Fin 2 → ℤ := Pi.single 0 1

/-- The second coordinate direction of the two-dimensional lattice. -/
private abbrev e₁ : Fin 2 → ℤ := Pi.single 1 1

/-- The value of `δ₀` at a lattice point. -/
private theorem deltaTwo_apply (j : Fin 2 → ℤ) :
    deltaTwo j = if j = 0 then (fun _ ↦ 1 : Fin 1 → ℝ) else 0 := by
  rw [deltaTwo, Finsupp.single_apply]
  simp only [eq_comm]

/-- The discrete squared norm of `δ₀` in two dimensions is `h²`. -/
private theorem gridNormSq_deltaTwo (h : ℝ) : gridNormSq h deltaTwo = h ^ 2 := by
  rw [gridNormSq_eq_sum_of_subset h deltaTwo Finsupp.support_single_subset]
  simp [deltaTwo, dotProduct]

/-- The discrete squared norm of a first difference of `δ₀` in two dimensions is `2`. -/
private theorem gridNormSq_fwdQuot_deltaTwo {h : ℝ} (hh : h ≠ 0) {d : Fin 2 → ℤ} (hd : d ≠ 0) :
    gridNormSq h (fwdQuot h d deltaTwo) = 2 := by
  have hne : -d ≠ 0 := neg_ne_zero.2 hd
  rw [gridNormSq_eq_sum_of_subset h _ (s := {-d, 0}) ?_, Finset.sum_pair hne]
  · simp [fwdQuot_apply, deltaTwo_apply, hd, hne, dotProduct]
    field_simp
    ring
  · intro j hj
    by_contra hjs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjs
    refine Finsupp.mem_support_iff.1 hj ?_
    have h1 : j + d ≠ 0 := fun e ↦ hjs.1 (eq_neg_of_add_eq_zero_left e)
    simp [fwdQuot_apply, deltaTwo_apply, h1, hjs.2]

/-- The discrete squared norm of the mixed difference `D₊₀ D₊₁ δ₀` in two dimensions is `4/h²`. -/
private theorem gridNormSq_fwdQuot_fwdQuot_deltaTwo {h : ℝ} (hh : h ≠ 0) :
    gridNormSq h (fwdQuot h e₀ (fwdQuot h e₁ deltaTwo)) = 4 / h ^ 2 := by
  have hval (j : Fin 2 → ℤ) : fwdQuot h e₀ (fwdQuot h e₁ deltaTwo) j =
      h⁻¹ • (h⁻¹ • (deltaTwo (j + e₀ + e₁) - deltaTwo (j + e₀)) -
        h⁻¹ • (deltaTwo (j + e₁) - deltaTwo j)) := by
    simp only [fwdQuot_apply]
  have h01 : -e₀ - e₁ ≠ -e₀ := by decide
  have h02 : -e₀ - e₁ ≠ -e₁ := by decide
  have h03 : -e₀ - e₁ ≠ 0 := by decide
  have h12 : -e₀ ≠ -e₁ := by decide
  have h13 : -e₀ ≠ 0 := by decide
  have h23 : -e₁ ≠ 0 := by decide
  rw [gridNormSq_eq_sum_of_subset h _ (s := {-e₀ - e₁, -e₀, -e₁, 0}) ?_,
    Finset.sum_insert (by simp [h01, h02, h03]), Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_pair h23]
  · simp only [hval, deltaTwo_apply]
    simp +decide [dotProduct]
    field_simp
    ring
  · intro j hj
    by_contra hjs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjs
    refine Finsupp.mem_support_iff.1 hj ?_
    have k1 : j + e₀ + e₁ ≠ 0 := fun e ↦ hjs.1 (sub_eq_zero.1 (by rw [← e]; abel))
    have k2 : j + e₀ ≠ 0 := fun e ↦ hjs.2.1 (sub_eq_zero.1 (by rw [← e]; abel))
    have k3 : j + e₁ ≠ 0 := fun e ↦ hjs.2.2.1 (sub_eq_zero.1 (by rw [← e]; abel))
    simp [hval, deltaTwo_apply, k1, k2, k3, hjs.2.2.2]

/-- **Two dimensions.** The right side of the discrete Sobolev inequality for `δ₀` in two
dimensions is `h² + 2h² (2/h²) + h² (4/h⁴) = h² + 4 + 4/h²`. -/
theorem sum_gridNormSq_fwdQuotPow_deltaTwo {h : ℝ} (hh : h ≠ 0) :
    ∑ s : Finset (Fin 2), gridNormSq h (fwdQuotPow h (indicatorIdx s) deltaTwo) =
      h ^ 2 + 4 + 4 / h ^ 2 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hsingle (i : Fin 2) : indicatorIdx ({i} : Finset (Fin 2)) = Pi.single i 1 := by
    rw [← Finset.insert_empty, indicatorIdx_insert (Finset.notMem_empty i), indicatorIdx_empty,
      zero_add]
  have i0 := hsingle 0
  have i1 := hsingle 1
  have i01 : indicatorIdx ({0, 1} : Finset (Fin 2)) = Pi.single 1 1 + Pi.single 0 1 := by
    rw [indicatorIdx_insert (by decide), i1]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), indicatorIdx_empty, i0, i1, i01, fwdQuotPow_zero_apply,
    fwdQuotPow_single_apply, fwdQuotPow_single_apply, fwdQuotPow_add_single,
    fwdQuotPow_single_apply, gridNormSq_deltaTwo, gridNormSq_fwdQuot_deltaTwo hh (by decide),
    gridNormSq_fwdQuot_deltaTwo hh (by decide), gridNormSq_fwdQuot_fwdQuot_deltaTwo hh]
  ring

/-- In two dimensions the discrete Sobolev inequality for `δ₀` reads `1 ≤ h² + 4 + 4/h²`: the
left side `|δ₀ 0|²` is `1`. -/
theorem deltaTwo_dotProduct_self_le_sum (h : ℝ) :
    deltaTwo 0 ⬝ᵥ deltaTwo 0 = 1 ∧ (1 : ℝ) ≤ h ^ 2 + 4 + 4 / h ^ 2 := by
  refine ⟨by simp [deltaTwo, dotProduct], ?_⟩
  have : 0 ≤ 4 / h ^ 2 := by positivity
  nlinarith [sq_nonneg h]

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
