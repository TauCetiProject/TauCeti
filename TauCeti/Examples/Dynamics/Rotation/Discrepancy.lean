/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Discrepancy.BadlyApproximable
public import TauCeti.NumberTheory.Discrepancy.Rotation
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.SqrtTwo
import TauCeti.Dynamics.Ergodic.GaussMap.Digit
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Star discrepancy of quadratic rotations and an irrational counterexample

We apply the star discrepancy form of H. Niederreiter's bound (*Random Number Generation
and Quasi-Monte Carlo Methods*, Corollary 3.5, p. 27) to the irrational rotations with
constant partial quotients `2`, `4` and `5` after the integer part. The explicit bounds hold
for every starting point. We bound the constants to three decimal places and check the
single-digit inequality for `K = 1, 3, 4`.

The theorem `exists_irrational_two_div_log_two_mul_log_lt_mul_starDiscrepancy` shows
that some irrational rotation has `N D*_N > (2 / log 2) log (N + 1)` at `N = 2997`.

The reported bound `N D_N / log (N + 1) ≤ 1.47` for 477 lengths up to 3000 is a
numerical experiment. The sample of lengths is unspecified, and `D_N` there is the
extreme discrepancy. The bounds below concern star discrepancy.
-/

public section

namespace TauCeti.RotationDiscrepancyExamples

open Finset Real

/-! ### Examples of bounded partial quotients -/

example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    N * starDiscrepancy (fun j : Fin N ↦ Int.fract (j * √2)) ≤ C * log N := by
  obtain ⟨C, hC⟩ :=
    exists_natCast_mul_starDiscrepancy_fract_le_log_of_badlyApproximable badlyApproximable_sqrt_two
  exact ⟨C, fun N hN ↦ by simpa only [zero_add] using hC N hN 0⟩

example {N : ℕ} (hN : 0 < N) (x : ℝ) :
    N * starDiscrepancy (fun j : Fin N ↦ Int.fract (x + j * √2)) <
      Nat.boundedQuotientConst 2 * log (N + 1) :=
  irrational_sqrt_two.natCast_mul_starDiscrepancy_fract_lt_of_partQuot_le
    (fun k ↦ (partQuot_sqrt_two k).le) hN x

-- For the two remaining rotations the fractional part determines the digit bound.
private theorem _root_.Irrational.mul_starDiscrepancy_fract_lt_of_inv_natCast_add_fract_eq_fract
    {α : ℝ} {K N : ℕ} (hα : Irrational α) (h : (K + Int.fract α)⁻¹ = Int.fract α)
    (hN : 0 < N) (x : ℝ) :
    N * starDiscrepancy (fun j : Fin N ↦ Int.fract (x + j * α)) <
      K.boundedQuotientConst * log (N + 1) :=
  hα.natCast_mul_starDiscrepancy_fract_lt_of_partQuot_le
    (fun k ↦ (partQuot_eq_of_inv_natCast_add_fract_eq_fract h k).le) hN x

-- The rotation [0; 4, 4, …].
example {N : ℕ} (hN : 0 < N) (x : ℝ) :
    N * starDiscrepancy (fun j : Fin N ↦ Int.fract (x + j * (√5 - 2))) <
      Nat.boundedQuotientConst 4 * log (N + 1) := by
  refine Irrational.mul_starDiscrepancy_fract_lt_of_inv_natCast_add_fract_eq_fract ?_ ?_ hN x
  · simpa using (by norm_num : Nat.Prime 5).irrational_sqrt.sub_natCast 2
  have hx : √5 - 2 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add]
    constructor <;> norm_num [le_sqrt, sqrt_lt']
  rw [Int.fract_eq_self.mpr hx]
  apply inv_eq_of_mul_eq_one_right
  linear_combination sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

-- The rotation [0; 5, 5, …].
example {N : ℕ} (hN : 0 < N) (x : ℝ) :
    N * starDiscrepancy (fun j : Fin N ↦ Int.fract (x + j * ((√29 - 5) / 2))) <
      Nat.boundedQuotientConst 5 * log (N + 1) := by
  refine Irrational.mul_starDiscrepancy_fract_lt_of_inv_natCast_add_fract_eq_fract ?_ ?_ hN x
  · simpa using ((by norm_num : Nat.Prime 29).irrational_sqrt.sub_natCast 5).div_natCast
      (by decide : 2 ≠ 0)
  have hx : (√29 - 5) / 2 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [Set.mem_Ico, le_div_iff₀ two_pos, div_lt_iff₀ two_pos, le_sub_iff_add_le, sub_lt_iff_lt_add]
    constructor <;> norm_num [le_sqrt, sqrt_lt']
  rw [Int.fract_eq_self.mpr hx]
  apply inv_eq_of_mul_eq_one_right
  linear_combination sq_sqrt (by norm_num : (0 : ℝ) ≤ 29) / 4

/-! ### Constants and the single-digit inequality -/

example : Nat.boundedQuotientConst 2 ∈ Set.Ioo (2.8845 : ℝ) 2.8855 := by
  rw [Nat.boundedQuotientConst_of_le_three (by decide), Set.mem_Ioo,
    lt_div_iff₀ (log_pos one_lt_two), div_lt_iff₀ (log_pos one_lt_two)]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

example : Nat.boundedQuotientConst 4 ∈ Set.Ioo (3.1065 : ℝ) 3.1075 := by
  have h5 : 0 < log 5 := log_pos (by norm_num)
  norm_num only [Nat.boundedQuotientConst_of_three_lt (by decide : 3 < 4), Set.mem_Ioo]
  rw [lt_div_iff₀ h5, div_lt_iff₀ h5]
  constructor <;> linarith [log_five_gt_d9, log_five_lt_d9]

example : Nat.boundedQuotientConst 5 ∈ Set.Ioo (3.3485 : ℝ) 3.3495 := by
  have h6 : 0 < log 6 := log_pos (by norm_num)
  norm_num only [Nat.boundedQuotientConst_of_three_lt (by decide : 3 < 5), Set.mem_Ioo]
  rw [lt_div_iff₀ h6, div_lt_iff₀ h6, ← (by norm_num : (2 : ℝ) * 3 = 6),
    log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_three_gt_d9, log_three_lt_d9]

example : Nat.boundedQuotientConst 1 * log 2 = 2 := by
  rw [Nat.boundedQuotientConst_of_le_three (by decide), div_mul_cancel₀ _ (log_pos one_lt_two).ne']

example : 3 ≤ Nat.boundedQuotientConst 3 * log 3 ∧
    Nat.boundedQuotientConst 3 * log 3 < 3.17 := by
  constructor
  · simpa only [Nat.cast_ofNat, (by norm_num : (2 : ℝ) + 1 = 3)] using
      natCast_add_one_le_boundedQuotientConst_mul_log
        (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
  · rw [Nat.boundedQuotientConst_of_le_three (by decide), div_mul_eq_mul_div,
      div_lt_iff₀ (log_pos one_lt_two)]
    linarith [log_two_gt_d9, log_three_lt_d9]

example : Nat.boundedQuotientConst 4 * log 5 = 5 := by
  norm_num only [Nat.boundedQuotientConst_of_three_lt (by decide : 3 < 4)]
  exact div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 5)).ne'

/-! ### Clustering near a rational rotation

The angle `1/3 + 10⁻⁹` is itself rational. The same clustering occurs for irrational
perturbations of `1/3` in the indicated range. -/

private theorem two_div_log_two_mul_log_2998_lt : 2 / log 2 * log 2998 < 23.11 := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 2998)
    (by norm_num : (2998 : ℝ) ≤ 3 * 10 ^ 3)
  rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat, log_ten_eq] at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ (log_pos one_lt_two)]
  linarith [log_two_gt_d9, log_three_lt_d9, log_five_lt_d9]

private theorem le_mul_starDiscrepancy_fract_one_div_three_add {δ : ℝ}
    (hδ : δ ∈ Set.Icc 0 (1 / 10 ^ 9)) :
    998.99 ≤ 2997 * starDiscrepancy (fun j : Fin 2997 ↦ Int.fract (j * (1 / 3 + δ))) := by
  let x := fun j : Fin 2997 ↦ Int.fract (j * (1 / 3 + δ))
  -- Since 2997 = 999 * 3, the pairs (i, 0) index the 999 multiples of three.
  have hc : (999 : ℝ) ≤ (univ.filter fun j ↦ x j < 0.000003).card := by
    rw [← Nat.cast_ofNat, Nat.cast_le, ← Fintype.card_fin 999, ← card_univ]
    apply card_le_card_of_injOn (fun i : Fin 999 ↦ finProdFinEquiv (i, (0 : Fin 3)))
    · intro i _
      have hi : (i.val : ℝ) < 999 := by exact_mod_cast i.isLt
      have he : 3 * (i.val : ℝ) * (1 / 3 + δ) = i.val + 3 * i.val * δ := by ring
      have hl : 3 * (i.val : ℝ) * δ < 0.000003 := by
        nlinarith [hδ.1, hδ.2]
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [x, finProdFinEquiv_apply_val, Fin.val_zero, zero_add,
        Nat.cast_mul, Nat.cast_ofNat, he, Int.fract_natCast_add]
      rw [Int.fract_eq_self.mpr ⟨mul_nonneg (by positivity) hδ.1, by linarith⟩]
      exact hl
    · exact (finProdFinEquiv.injective.comp (Prod.mk_left_injective (0 : Fin 3))).injOn
  have h := abs_card_filter_sub_mul_le_mul_starDiscrepancy x
    (by norm_num : (0.000003 : ℝ) ∈ Set.Icc 0 1)
  refine le_trans ?_ ((le_abs_self _).trans h)
  linarith

example : 998.99 ≤ 2997 * starDiscrepancy
    (fun j : Fin 2997 ↦ Int.fract (j * (1 / 3 + 1 / 10 ^ 9))) :=
  le_mul_starDiscrepancy_fract_one_div_three_add ⟨by norm_num, le_rfl⟩

/-- Irrationality alone does not suffice for the logarithmic discrepancy bound with
constant `2 / log 2`. It can fail already at `N = 2997`. -/
theorem exists_irrational_two_div_log_two_mul_log_lt_mul_starDiscrepancy :
    ∃ α : ℝ, Irrational α ∧ 2 / log 2 * log 2998 <
      2997 * starDiscrepancy (fun j : Fin 2997 ↦ Int.fract (j * α)) := by
  obtain ⟨δ, hi, h₀, h₁⟩ := exists_irrational_btwn (by norm_num : (0 : ℝ) < 1 / 10 ^ 9)
  refine ⟨1 / 3 + δ, by simpa using hi.ratCast_add (1 / 3), ?_⟩
  exact two_div_log_two_mul_log_2998_lt.trans_le
    (le_trans (by norm_num) (le_mul_starDiscrepancy_fract_one_div_three_add ⟨h₀.le, h₁.le⟩))

end TauCeti.RotationDiscrepancyExamples
