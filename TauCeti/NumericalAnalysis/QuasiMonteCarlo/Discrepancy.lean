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
in the closed unit cube is `starDiscrepancy`. Since the count fraction and coordinate product
both lie in the unit interval, `localDiscrepancy_abs_le_one` bounds the absolute local
discrepancy and yields `starDiscrepancy_le_one`.
-/

public section

open scoped ENNReal

namespace TauCeti.NumericalAnalysis

variable {n s : ℕ}

open Classical in
/-- The signed difference between the fraction of indices of `P` in the closed box `Set.Icc 0 x`
and the coordinate product of `x` (the box volume for a corner in the unit cube).
Repeated points count with multiplicity, and the counting term is zero when `n = 0`. -/
noncomputable def localDiscrepancy (P : Fin n → Fin s → ℝ) (x : Fin s → ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ P i ∈ Set.Icc 0 x).card : ℝ) / n - ∏ j, x j

open Classical in
/-- The defining formula for `localDiscrepancy P x` as the fraction of indices in
`Set.Icc 0 x` minus the coordinate product of `x`. This is not a simp rule: it would expand
every occurrence of `localDiscrepancy` into a classical count. -/
theorem localDiscrepancy_eq_card_div_sub_prod (P : Fin n → Fin s → ℝ) (x : Fin s → ℝ) :
    localDiscrepancy P x =
      ((Finset.univ.filter fun i ↦ P i ∈ Set.Icc 0 x).card : ℝ) / n - ∏ j, x j :=
  (rfl)

/-- The normalized count of indices in `Set.Icc 0 x` lies in the unit interval. -/
theorem localDiscrepancy_count_div_mem_Icc (P : Fin n → Fin s → ℝ) (x : Fin s → ℝ) :
    ((Finset.univ.filter fun i ↦ P i ∈ Set.Icc 0 x).card : ℝ) / n ∈ Set.Icc 0 1 := by
  classical
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · apply div_le_one_of_le₀
    · exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n))
    · exact Nat.cast_nonneg _

/-- The coordinate product lies in the unit interval for a corner in the closed unit cube. -/
theorem prod_mem_Icc_of_mem_Icc {x : Fin s → ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∏ j, x j ∈ Set.Icc 0 1 := by
  constructor
  · exact Finset.prod_nonneg fun j _ ↦ hx.1 j
  · exact Finset.prod_le_one₀ (fun j _ ↦ hx.1 j) (fun j _ ↦ hx.2 j)

/-- The absolute value of `localDiscrepancy P x` is at most `1` for every corner `x` in
 the closed unit cube, including for the empty sample. -/
theorem localDiscrepancy_abs_le_one (P : Fin n → Fin s → ℝ)
    {x : Fin s → ℝ} (hx : x ∈ Set.Icc 0 1) : |localDiscrepancy P x| ≤ 1 := by
  rw [localDiscrepancy_eq_card_div_sub_prod]
  have hcount := localDiscrepancy_count_div_mem_Icc P x
  have hvol := prod_mem_Icc_of_mem_Icc hx
  exact abs_le.mpr ⟨by linarith [hcount.1, hvol.2], by linarith [hcount.2, hvol.1]⟩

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

/-- Each corner value in the closed unit cube is bounded by the star discrepancy. -/
theorem ofReal_abs_localDiscrepancy_le_starDiscrepancy (P : Fin n → Fin s → ℝ)
    {x : Fin s → ℝ} (hx : x ∈ Set.Icc 0 1) :
    ENNReal.ofReal |localDiscrepancy P x| ≤ starDiscrepancy P := by
  rw [starDiscrepancy_eq_iSup]
  exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)

/-- An upper bound for the absolute local discrepancy at every corner of the closed unit cube
also bounds the star discrepancy. -/
theorem starDiscrepancy_le (P : Fin n → Fin s → ℝ) {c : ℝ≥0∞}
    (h : ∀ x ∈ Set.Icc (0 : Fin s → ℝ) 1, ENNReal.ofReal |localDiscrepancy P x| ≤ c) :
    starDiscrepancy P ≤ c := by
  rw [starDiscrepancy_eq_iSup]
  exact iSup_le fun x ↦ iSup_le (h x)

/-- The star discrepancy of any indexed family of points is at most `1`. -/
@[simp]
theorem starDiscrepancy_le_one (P : Fin n → Fin s → ℝ) : starDiscrepancy P ≤ 1 := by
  exact starDiscrepancy_le P fun x hx ↦ ENNReal.ofReal_le_one.mpr
    (localDiscrepancy_abs_le_one P hx)

/-- Star discrepancy is strictly less than infinity, since it is at most one. -/
theorem starDiscrepancy_lt_top (P : Fin n → Fin s → ℝ) : starDiscrepancy P < ∞ :=
  (starDiscrepancy_le_one P).trans_lt ENNReal.one_lt_top

/-- Star discrepancy is finite. -/
theorem starDiscrepancy_ne_top (P : Fin n → Fin s → ℝ) : starDiscrepancy P ≠ ∞ :=
  (starDiscrepancy_lt_top P).ne

/-- Each local discrepancy is bounded by the real value of star discrepancy in the closed unit
cube. -/
theorem abs_localDiscrepancy_le_starDiscrepancy_toReal (P : Fin n → Fin s → ℝ)
    {x : Fin s → ℝ} (hx : x ∈ Set.Icc 0 1) :
    |localDiscrepancy P x| ≤ (starDiscrepancy P).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal (starDiscrepancy_ne_top P)).mp
  exact ofReal_abs_localDiscrepancy_le_starDiscrepancy P hx

end TauCeti.NumericalAnalysis
