/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Local and star discrepancy

For an indexed point set, `localDiscrepancy` compares the fraction of points in the closed
anchored box `Set.Icc 0 x` with its volume. The supremum of its absolute value over corners
in the closed unit cube is `starDiscrepancy`. The bound `starDiscrepancy_le_one` follows from
the count fraction and the product of the coordinates both lying in the unit interval.
-/

public section

open scoped ENNReal

namespace TauCeti.Probability

variable {n s : ℕ}

open Classical in
/-- The signed difference between the fraction of indices of `P` in the closed box `Set.Icc 0 x`
and the coordinate product of `x` (the box volume for a corner in the unit cube).
Repeated points count with multiplicity, and the counting term is zero when `n = 0`. -/
noncomputable def localDiscrepancy (P : Fin n → Fin s → ℝ) (x : Fin s → ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ P i ∈ Set.Icc 0 x).card : ℝ) / n - ∏ j, x j

open Classical in
/-- The formula for `localDiscrepancy P x` counts indices of `P` in the closed box
`Set.Icc 0 x` and subtracts the coordinate product from the resulting fraction. -/
@[simp]
theorem localDiscrepancy_apply (P : Fin n → Fin s → ℝ) (x : Fin s → ℝ) :
    localDiscrepancy P x =
      ((Finset.univ.filter fun i ↦ P i ∈ Set.Icc 0 x).card : ℝ) / n - ∏ j, x j :=
  (rfl)

/-- The supremum in `ℝ≥0∞` of the absolute local discrepancy of `P` over corners in the
closed unit cube. See Dick–Kuo–Sloan, *High-dimensional integration: the quasi-Monte Carlo
way*, (3.16). -/
noncomputable def starDiscrepancy (P : Fin n → Fin s → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Set.Icc (0 : Fin s → ℝ) 1, ENNReal.ofReal |localDiscrepancy P x|

/-- The formula for `starDiscrepancy P` as a supremum over the closed unit cube. -/
theorem starDiscrepancy_eq_iSup (P : Fin n → Fin s → ℝ) :
    starDiscrepancy P =
      ⨆ x ∈ Set.Icc (0 : Fin s → ℝ) 1, ENNReal.ofReal |localDiscrepancy P x| :=
  (rfl)

/-- The star discrepancy of any indexed family of points is at most `1`. -/
@[simp]
theorem starDiscrepancy_le_one (P : Fin n → Fin s → ℝ) : starDiscrepancy P ≤ 1  := by
  classical
  rw [starDiscrepancy_eq_iSup]
  refine iSup_le fun x ↦ iSup_le fun hx ↦ ENNReal.ofReal_le_one.mpr ?_
  rw [localDiscrepancy_apply]
  let count := (Finset.univ.filter fun i ↦ P i ∈ Set.Icc 0 x).card
  have hcount : count ≤ n :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  have hfrac₀ : 0 ≤ (count : ℝ) / n :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfrac₁ : (count : ℝ) / n ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr hcount) (Nat.cast_nonneg _)
  have hx₀ (j : Fin s) : 0 ≤ x j := hx.1 j
  have hx₁ (j : Fin s) : x j ≤ 1 := hx.2 j
  have hvol₀ : 0 ≤ ∏ j, x j := Finset.prod_nonneg fun j _ ↦ hx₀ j
  have hvol₁ : ∏ j, x j ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ hx₀ j) (fun j _ ↦ hx₁ j)
  have habs : |(count : ℝ) / n - ∏ j, x j| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact habs

end TauCeti.Probability
