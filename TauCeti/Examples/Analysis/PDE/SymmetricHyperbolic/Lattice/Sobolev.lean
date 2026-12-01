/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Sobolev
public import TauCeti.Examples.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Checks for the discrete Sobolev inequality

Checks of the discrete Sobolev inequality with one component, for the unit state
`δ₀ = unitAtOrigin n` at the origin of the `n`-dimensional lattice:

* in one dimension the right side `Σ_s ‖D₊^{1_s} δ₀‖²_h` is `h + 2/h`, while the left side
  `|δ₀ 0|²` is `1`;
* the difference terms are needed: no bound `|v 0|² ≤ C ‖v‖²_h` holds for all `h > 0`, since
  `‖unitAtOrigin 1‖²_h = h`;
* in two dimensions the right side is `h² + 2h² (2/h²) + h² (4/h⁴) = h² + 4 + 4/h²` for `h ≠ 0`
  (`sum_gridNormSq_fwdQuotPow_unitAtOrigin_two`), at least the left side `1`
  (`unitAtOrigin_two_dotProduct_self_le_sum`).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

/-- The value of `unitAtOrigin n` at the origin has squared length `1`. -/
theorem unitAtOrigin_dotProduct_self (n : ℕ) : unitAtOrigin n 0 ⬝ᵥ unitAtOrigin n 0 = 1 := by
  simp [unitAtOrigin, dotProduct]

/-- The discrete squared norm of `unitAtOrigin n` is `hⁿ`. -/
theorem gridNormSq_unitAtOrigin (n : ℕ) (h : ℝ) : gridNormSq h (unitAtOrigin n) = h ^ n := by
  rw [gridNormSq_eq_sum_of_subset h (unitAtOrigin n) Finsupp.support_single_subset]
  simp [unitAtOrigin, dotProduct]

/-- A forward difference of `unitAtOrigin n` in direction `d` is supported on `{-d, 0}`. -/
private theorem support_fwdQuot_unitAtOrigin_subset {n : ℕ} (h : ℝ) (d : Fin n → ℤ) :
    (fwdQuot h d (unitAtOrigin n)).support ⊆ {-d, 0} := by
  simpa using (support_fwdQuot_subset h d (unitAtOrigin n)).trans
    (Finset.union_subset_union (Finset.image_subset_image Finsupp.support_single_subset)
      Finsupp.support_single_subset)

/-- The discrete squared norm of a forward difference of `unitAtOrigin n` in a direction
`d ≠ 0` is `2 hⁿ / h²`. -/
theorem gridNormSq_fwdQuot_unitAtOrigin {n : ℕ} (h : ℝ) {d : Fin n → ℤ} (hd : d ≠ 0) :
    gridNormSq h (fwdQuot h d (unitAtOrigin n)) = 2 * h ^ n / h ^ 2 := by
  have hne : -d ≠ 0 := neg_ne_zero.2 hd
  rw [gridNormSq_eq_sum_of_subset h _ (support_fwdQuot_unitAtOrigin_subset h d),
    Finset.sum_pair hne]
  suffices h ^ n * (h⁻¹ * h⁻¹ + h⁻¹ * h⁻¹) = 2 * h ^ n / h ^ 2 by
    simpa [unitAtOrigin, Finsupp.single_apply, hd, hne.symm, dotProduct]
  ring

/-- The right side of the discrete Sobolev inequality for `unitAtOrigin 1` is `h + 2 / h`. -/
theorem sum_gridNormSq_fwdQuotPow_unitAtOrigin_one (h : ℝ) :
    ∑ s : Finset (Fin 1), gridNormSq h (fwdQuotPow h (indicatorIdx s) (unitAtOrigin 1)) =
      h + 2 / h := by
  have huniv : (Finset.univ : Finset (Fin 1)) = insert 0 ∅ := by decide
  rw [← Finset.powerset_univ, huniv, Finset.sum_powerset_insert (Finset.notMem_empty 0),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton,
    indicatorIdx_insert (Finset.notMem_empty 0), indicatorIdx_empty, zero_add,
    fwdQuotPow_zero_apply, fwdQuotPow_single_apply, gridNormSq_unitAtOrigin,
    gridNormSq_fwdQuot_unitAtOrigin h (by decide)]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · field_simp

/-- The difference terms are needed: no bound `|v 0|² ≤ C ‖v‖²_h` holds uniformly in `h > 0`. -/
theorem not_exists_forall_dotProduct_self_le_mul_gridNormSq :
    ¬ ∃ C : ℝ, ∀ h > 0, ∀ v : State 1 1, v 0 ⬝ᵥ v 0 ≤ C * gridNormSq h v := by
  rintro ⟨C, hC⟩
  have hpos : 0 < 2 * (|C| + 1) := by positivity
  have := hC (1 / (2 * (|C| + 1))) (by positivity) (unitAtOrigin 1)
  rw [unitAtOrigin_dotProduct_self, gridNormSq_unitAtOrigin, pow_one, mul_one_div,
    le_div_iff₀ hpos] at this
  linarith [le_abs_self C]

/-! ### Two dimensions -/

/-- The first coordinate direction of the two-dimensional lattice. -/
private abbrev e₀ : Fin 2 → ℤ := Pi.single 0 1

/-- The second coordinate direction of the two-dimensional lattice. -/
private abbrev e₁ : Fin 2 → ℤ := Pi.single 1 1

/-- The discrete squared norm of the mixed difference `D₊₀ D₊₁ (unitAtOrigin 2)` is `4/h²`. -/
private theorem gridNormSq_fwdQuot_fwdQuot_unitAtOrigin_two (h : ℝ) :
    gridNormSq h (fwdQuot h e₀ (fwdQuot h e₁ (unitAtOrigin 2))) = 4 / h ^ 2 := by
  have hsub :
      (fwdQuot h e₀ (fwdQuot h e₁ (unitAtOrigin 2))).support ⊆ {-e₁, -e₁ - e₀, -e₀, 0} := by
    simpa using (support_fwdQuot_subset h e₀ _).trans
      (Finset.union_subset_union
        (Finset.image_subset_image (support_fwdQuot_unitAtOrigin_subset h e₁))
        (support_fwdQuot_unitAtOrigin_subset h e₁))
  rw [gridNormSq_eq_sum_of_subset h _ hsub, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  suffices h ^ 2 * (h⁻¹ * h⁻¹ * (h⁻¹ * h⁻¹) + (h⁻¹ * h⁻¹ * (h⁻¹ * h⁻¹) +
      (h⁻¹ * h⁻¹ * (h⁻¹ * h⁻¹) + h⁻¹ * h⁻¹ * (h⁻¹ * h⁻¹)))) = 4 / h ^ 2 by
    simpa +decide [unitAtOrigin, dotProduct]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · field_simp
    ring

/-- **Two dimensions.** The right side of the discrete Sobolev inequality for `unitAtOrigin 2` is
`h² + 2h² (2/h²) + h² (4/h⁴) = h² + 4 + 4/h²` for `h ≠ 0`. -/
theorem sum_gridNormSq_fwdQuotPow_unitAtOrigin_two {h : ℝ} (hh : h ≠ 0) :
    ∑ s : Finset (Fin 2), gridNormSq h (fwdQuotPow h (indicatorIdx s) (unitAtOrigin 2)) =
      h ^ 2 + 4 + 4 / h ^ 2 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hsingle (i : Fin 2) : indicatorIdx ({i} : Finset (Fin 2)) = Pi.single i 1 := by
    rw [← Finset.insert_empty, indicatorIdx_insert (Finset.notMem_empty i), indicatorIdx_empty,
      zero_add]
  have i01 : indicatorIdx ({0, 1} : Finset (Fin 2)) = Pi.single 1 1 + Pi.single 0 1 := by
    rw [indicatorIdx_insert (by decide), hsingle]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [indicatorIdx_empty, hsingle, i01, fwdQuotPow_zero_apply, fwdQuotPow_single_apply,
    fwdQuotPow_add_single, gridNormSq_unitAtOrigin,
    gridNormSq_fwdQuot_unitAtOrigin h (Pi.single_ne_zero_iff.2 one_ne_zero),
    gridNormSq_fwdQuot_fwdQuot_unitAtOrigin_two]
  field_simp
  ring

/-- **Two dimensions.** The discrete Sobolev inequality for `unitAtOrigin 2` at the origin,
checked from the closed form `1 ≤ h² + 4 + 4/h²` of its right side. -/
theorem unitAtOrigin_two_dotProduct_self_le_sum {h : ℝ} (hh : h ≠ 0) :
    unitAtOrigin 2 0 ⬝ᵥ unitAtOrigin 2 0 ≤
      ∑ s : Finset (Fin 2), gridNormSq h (fwdQuotPow h (indicatorIdx s) (unitAtOrigin 2)) := by
  rw [unitAtOrigin_dotProduct_self, sum_gridNormSq_fwdQuotPow_unitAtOrigin_two hh]
  have : 0 ≤ 4 / h ^ 2 := by positivity
  nlinarith [sq_nonneg h]

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
