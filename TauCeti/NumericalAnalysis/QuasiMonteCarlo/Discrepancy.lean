/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Topology.UnitInterval
import TauCeti.Data.Finset.Card

/-!
# Local and star discrepancy

For an indexed point set, `localDiscrepancy` compares the fraction of points in the closed
anchored box `Set.Icc 0 x` with its volume. The supremum of its absolute value over corners
in the closed unit cube is `starDiscrepancy`. Since the count fraction and coordinate product
both lie in the unit interval, `abs_localDiscrepancy_le_one` bounds the absolute local
discrepancy and yields `starDiscrepancy_le_one`.
The number `pointCount P S` of points of `P` in a set `S` is additive over disjoint finite
unions (`pointCount_biUnion`), subadditive over finite covers (`pointCount_le_sum`), and gives
`localDiscrepancy` through `localDiscrepancy_eq_pointCount_div_sub_prod`.
In one dimension, `midpointRule` gives the sample points,
`localDiscrepancy_midpointRule_eq` counts them using the natural floor,
and `starDiscrepancy_midpointRule_eq` gives the exact discrepancy for a nonempty midpoint rule.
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

/-! ### Point counts -/

open Classical in
/-- The number of indices `i` with `P i ∈ S`, counted with multiplicity. -/
noncomputable def pointCount (P : Fin n → Fin s → ℝ) (S : Set (Fin s → ℝ)) : ℕ :=
  (Finset.univ.filter fun i ↦ P i ∈ S).card

/-- `pointCount P S` is the number of indices `i` with `P i ∈ S`, for any decidability
instance. -/
theorem pointCount_eq_card_filter (P : Fin n → Fin s → ℝ) (S : Set (Fin s → ℝ))
    [DecidablePred fun i ↦ P i ∈ S] :
    pointCount P S = (Finset.univ.filter fun i ↦ P i ∈ S).card := by
  rw [pointCount]
  congr 1
  ext i
  simp

/-- The local discrepancy of `P` at `x` is the fraction of points of `P` in `Set.Icc 0 x`
minus the coordinate product of `x`. -/
theorem localDiscrepancy_eq_pointCount_div_sub_prod (P : Fin n → Fin s → ℝ) (x : Fin s → ℝ) :
    localDiscrepancy P x = (pointCount P (Set.Icc 0 x) : ℝ) / n - ∏ j, x j := by
  classical
  rw [localDiscrepancy_eq_card_div_sub_prod, pointCount_eq_card_filter]

/-- Sets that contain the same points of `P` have the same point count. -/
theorem pointCount_congr (P : Fin n → Fin s → ℝ) {S T : Set (Fin s → ℝ)}
    (h : ∀ i, P i ∈ S ↔ P i ∈ T) : pointCount P S = pointCount P T := by
  classical
  simp only [pointCount_eq_card_filter, h]

/-- The point count is additive over a finite family of pairwise disjoint sets. -/
theorem pointCount_biUnion (P : Fin n → Fin s → ℝ) {ι : Type*} {I : Finset ι}
    {S : ι → Set (Fin s → ℝ)} (hS : (I : Set ι).PairwiseDisjoint S) :
    pointCount P (⋃ p ∈ I, S p) = ∑ p ∈ I, pointCount P (S p) := by
  classical
  simp only [pointCount_eq_card_filter, Set.mem_iUnion, exists_prop]
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp
  · intro p hp q hq hpq
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    exact fun i _ hip hiq ↦ Set.disjoint_left.1 (hS hp hq hpq) hip hiq

/-- The point count of a set covered by a finite family is at most the sum of the point counts
of the family. -/
theorem pointCount_le_sum (P : Fin n → Fin s → ℝ) {ι : Type*} (I : Finset ι)
    (S : ι → Set (Fin s → ℝ)) {R : Set (Fin s → ℝ)} (hR : R ⊆ ⋃ p ∈ I, S p) :
    pointCount P R ≤ ∑ p ∈ I, pointCount P (S p) := by
  classical
  simp only [pointCount_eq_card_filter]
  refine le_trans ?_ (Finset.card_biUnion_le (s := I)
    (t := fun p ↦ Finset.univ.filter fun i ↦ P i ∈ S p))
  refine Finset.card_le_card fun i hi ↦ ?_
  obtain ⟨p, hp, hip⟩ := Set.mem_iUnion₂.1 (hR (Finset.mem_filter.1 hi).2)
  exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨Finset.mem_univ _, hip⟩⟩

/-- Splitting a set `U` along a set `A` splits its point count. -/
theorem pointCount_inter_add_sdiff (P : Fin n → Fin s → ℝ) (U A : Set (Fin s → ℝ)) :
    pointCount P (U ∩ A) + pointCount P (U \ A) = pointCount P U := by
  classical
  simp only [pointCount_eq_card_filter, Set.mem_inter_iff, Set.mem_sdiff]
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i ↦ P i ∈ U)
    (fun i ↦ P i ∈ A), Finset.filter_filter, Finset.filter_filter]

/-- The absolute value of `localDiscrepancy P x` is at most `1` for every corner `x` in
 the closed unit cube, including for the empty sample. -/
theorem abs_localDiscrepancy_le_one (P : Fin n → Fin s → ℝ)
    {x : Fin s → ℝ} (hx : x ∈ Set.Icc 0 1) : |localDiscrepancy P x| ≤ 1 := by
  rw [localDiscrepancy_eq_card_div_sub_prod]
  classical
  have hcount : ((Finset.univ.filter fun i ↦ P i ∈ Set.Icc 0 x).card : ℝ) / n ∈ Set.Icc 0 1 := by
    simpa only [Fintype.card_fin] using
      (Finset.univ.filter fun i ↦ P i ∈ Set.Icc 0 x).card_div_fintype_card_mem_Icc (K := ℝ)
  have hvol : ∏ j, x j ∈ Set.Icc (0 : ℝ) 1 :=
    unitInterval.prod_mem fun j _ ↦ ⟨hx.1 j, hx.2 j⟩
  exact abs_sub_le_of_nonneg_of_le hcount.1 hcount.2 hvol.1 hvol.2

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
    (abs_localDiscrepancy_le_one P hx)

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

/-- The points of the one-dimensional midpoint rule. -/
noncomputable def midpointRule (n : ℕ) : Fin n → Fin 1 → ℝ :=
  fun i _ ↦ (2 * (i.val : ℝ) + 1) / (2 * n)

/-- The value of the one-dimensional midpoint rule at an index and coordinate. -/
@[simp] theorem midpointRule_apply (n : ℕ) (i : Fin n) (j : Fin 1) :
    midpointRule n i j = (2 * (i.val : ℝ) + 1) / (2 * n) := by rfl

/-- A midpoint of the one-dimensional rule lies in the closed anchored interval exactly when
its index is below the natural floor cutoff. This is not a simp lemma because `Set.mem_Icc`
already rewrites the left-hand side to inequalities. -/
theorem midpointRule_apply_mem_Icc_iff {n : ℕ} {i : Fin n} {x : Fin 1 → ℝ} :
    midpointRule n i ∈ Set.Icc 0 x ↔
      i.val < ⌊(n : ℝ) * x 0 + 1 / 2⌋₊ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hden : (0 : ℝ) < 2 * n := by positivity
  have hnonneg : 0 ≤ midpointRule n i 0 := by rw [midpointRule_apply]; positivity
  have hcut : midpointRule n i 0 ≤ x 0 ↔
      i.val < ⌊(n : ℝ) * x 0 + 1 / 2⌋₊ := by
    rw [midpointRule_apply, div_le_iff₀ hden, ← Nat.succ_le_iff,
      Nat.le_floor_iff' (Nat.succ_ne_zero _),
      Nat.cast_succ]
    constructor <;> intro h <;> linarith
  refine ⟨fun h ↦ hcut.mp (h.2 0), fun h ↦ ⟨fun _ ↦ hnonneg, fun j ↦ ?_⟩⟩
  simpa only [Fin.eq_zero j] using hcut.mpr h

/-- The local discrepancy of the one-dimensional midpoint rule is computed by counting
midpoints in the closed interval up to `x 0` using the natural floor, capped at `n`. -/
theorem localDiscrepancy_midpointRule_eq (n : ℕ) (x : Fin 1 → ℝ) :
    localDiscrepancy (midpointRule n) x =
      ((min n ⌊(n : ℝ) * x 0 + 1 / 2⌋₊ : ℕ) : ℝ) / n - x 0 := by
  classical
  simp only [localDiscrepancy_eq_card_div_sub_prod, midpointRule_apply_mem_Icc_iff,
    Fin.card_filter_val_lt, Fin.prod_univ_one]

/-- The star discrepancy of the one-dimensional midpoint rule with `n > 0` points is
`1 / (2 * n)`, attained at the first midpoint for closed anchored intervals. -/
theorem starDiscrepancy_midpointRule_eq {n : ℕ} (hn : 0 < n) :
    starDiscrepancy (midpointRule n) =
      ENNReal.ofReal (1 / (2 * n)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← div_div]
  refine le_antisymm (starDiscrepancy_le _ fun x hx ↦ ?_) ?_
  · apply ENNReal.ofReal_mono
    rw [localDiscrepancy_midpointRule_eq]
    set y : ℝ := (n : ℝ) * x 0 + 1 / 2 with hy
    have hy₀ : 0 ≤ y := add_nonneg (mul_nonneg hnR.le (hx.1 0)) (by positivity)
    have hfloor : ⌊y⌋₊ ≤ n := by
      have hmul : (n : ℝ) * x 0 ≤ n := mul_le_of_le_one_right hnR.le (hx.2 0)
      rw [← Nat.lt_succ_iff, Nat.floor_lt hy₀, Nat.cast_succ]
      linarith only [hmul, hy]
    have hscaled : (⌊y⌋₊ : ℝ) / n - x 0 = ((⌊y⌋₊ : ℝ) - n * x 0) / n := by
      rw [sub_div, mul_div_cancel_left₀ _ hnR.ne']
    rw [min_eq_right hfloor, hscaled, abs_div, abs_of_pos hnR]
    apply (div_le_div_iff_of_pos_right hnR).2
    exact abs_le.mpr
      ⟨by linarith only [hy, Nat.lt_floor_add_one y], by linarith only [hy, Nat.floor_le hy₀]⟩
  · set c : ℝ := (1 / 2) / n
    have hc₀ : 0 ≤ c := by positivity
    have hc₁ : c ≤ 1 :=
      div_le_one_of_le₀ ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans (Nat.one_le_cast.mpr hn)) hnR.le
    have hx : (fun _ : Fin 1 ↦ c) ∈ Set.Icc 0 1 := ⟨fun _ ↦ hc₀, fun _ ↦ hc₁⟩
    have hfirst : (n : ℝ) * c + 1 / 2 = 1 := by
      rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hnR.ne']
      norm_num
    have hlocal :
        localDiscrepancy (midpointRule n)
          (fun _ : Fin 1 ↦ c) = c := by
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have hcount : min n ⌊(n : ℝ) * c + 1 / 2⌋₊ = 1 := by
        rw [hfirst, Nat.floor_one, min_eq_right hn]
      rw [localDiscrepancy_midpointRule_eq, hcount, Nat.cast_one]
      rw [← sub_div, hhalf]
    rw [← abs_of_nonneg hc₀, ← hlocal]
    exact ofReal_abs_localDiscrepancy_le_starDiscrepancy _ hx

end TauCeti.NumericalAnalysis
