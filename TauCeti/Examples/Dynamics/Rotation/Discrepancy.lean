/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Discrepancy.BadlyApproximable
public import TauCeti.NumberTheory.Discrepancy.Rotation
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.SqrtTwo
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Zeckendorf
import TauCeti.Dynamics.Ergodic.GaussMap.Digit
import TauCeti.Analysis.Real.Sqrt.DecimalBounds
import TauCeti.Examples.Dynamics.Rotation.SqrtTwo
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Star discrepancy of quadratic rotations and an irrational counterexample

We compute the star discrepancy of the samples `(0)`, `(1/2)` and `(0, 1/2)`, for which the
concatenation inequality is strict. For blocks of `8` points of the golden rotation and `12`
points of the rotation by `√2`, and for the first `100` and `28` points of these rotations, we
bound the size-weighted star discrepancy below by counting the points under one cut. With the
upper bounds of Niederreiter's Theorem 3.3 (*Random Number Generation and Quasi-Monte Carlo
Methods*, p. 26) this brackets each value. The lower bounds show that the block bound
`1 + q_k / q_{k+1}` cannot be replaced by the bound `1` of equally spaced points, and that
`N D*_N(φ) ≤ 2` fails at `N = 100`. At `N = 1` the rotation by `√2` shows that the digit
bound `∑ (b_k + 1)` cannot be replaced by the digit sum `∑ b_k`.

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

/-! ### Concatenation of two one-point samples

The samples `(0)` and `(1/2)` have star discrepancies `1` and `1/2`, and their concatenation
`(0, 1/2)` has star discrepancy `1/2`, so that `2 D*(0, 1/2) = 1 < 1 · 1 + 1 · (1/2)`. -/

example : starDiscrepancy ![(0 : ℝ)] = 1 := by
  refine le_antisymm (starDiscrepancy_le_of_forall _ fun t ht ↦
    abs_card_filter_div_sub_le_one _ ht) ?_
  simpa using one_le_mul_starDiscrepancy ![(0 : ℝ)] (i := 0) le_rfl

example : starDiscrepancy ![(1 / 2 : ℝ)] = 1 / 2 := by
  refine le_antisymm (starDiscrepancy_le_of_forall _ fun t ht ↦ ?_) ?_
  · rw [card_filter, Fin.sum_univ_one, Matrix.cons_val_zero]
    obtain ⟨h0, h1⟩ := ht
    split_ifs <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith
  · simpa using abs_card_filter_div_sub_le_starDiscrepancy ![(1 / 2 : ℝ)] one_ne_zero
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩

example : starDiscrepancy (Fin.append ![(0 : ℝ)] ![1 / 2]) = 1 / 2 := by
  have hlow := one_le_mul_starDiscrepancy (Fin.append ![(0 : ℝ)] ![1 / 2])
    (i := Fin.castAdd 1 0) (by rw [Fin.append_left]; simp)
  have hup : ((1 + 1 : ℕ) : ℝ) * starDiscrepancy (Fin.append ![(0 : ℝ)] ![1 / 2]) ≤ 1 := by
    refine (mul_starDiscrepancy_le_iff _).mpr fun t ht ↦ ?_
    rw [card_filter, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_one, Matrix.cons_val_zero,
      Nat.cast_add]
    obtain ⟨h0, h1⟩ := ht
    rcases h0.eq_or_lt with rfl | hpos
    · norm_num
    rcases le_or_gt t (1 / 2) with hle | hlt
    · simp only [hpos, hle.not_gt, ite_true, ite_false]
      rw [abs_le]
      constructor <;> push_cast <;> linarith
    · simp only [hpos, hlt, ite_true]
      rw [abs_le]
      constructor <;> push_cast <;> linarith
  norm_num at hlow hup
  linarith

/-! ### Lower bounds from one cut

If `lo ≤ α ≤ hi`, then `{j α} ≤ j hi - ⌊j lo⌋`. So the indices `j` with `j hi < ⌊j lo⌋ + t`
have `{j α} < t`, and a decimal enclosure of `α` lets `norm_num` certify them. -/

/-- The certified indices below a cut give a lower bound for the size-weighted star
discrepancy of the orbit `{j α}`, `j < N`. -/
private theorem card_sub_mul_le_mul_starDiscrepancy_fract {N : ℕ} {α lo hi t : ℝ}
    (hα : α ∈ Set.Icc lo hi) (ht : 0 ≤ t) (S : Finset ℕ)
    (hS : ∀ j ∈ S, j < N ∧ j * hi < ⌊j * lo⌋ + t) :
    S.card - N * t ≤ N * starDiscrepancy (fun j : Fin N ↦ Int.fract (j * α)) := by
  let F := univ.filter fun j : Fin N ↦ Int.fract (j * α) < t
  have hcard : S.card ≤ F.card := by
    rw [← card_map Fin.valEmbedding]
    refine card_le_card fun j hj ↦ mem_map.mpr
      ⟨⟨j, (hS j hj).1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hfl : (⌊j * lo⌋ : ℝ) ≤ ⌊j * α⌋ :=
      Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left hα.1 hj0))
    have hup : j * α ≤ j * hi := mul_le_mul_of_nonneg_left hα.2 hj0
    rw [← Int.self_sub_floor]
    linarith [(hS j hj).2]
  have hc : (S.card : ℝ) ≤ F.card := Nat.cast_le.mpr hcard
  rcases le_or_gt t 1 with ht1 | ht1
  · linarith [(le_abs_self _).trans (abs_card_filter_sub_mul_le_mul_starDiscrepancy
      (fun j : Fin N ↦ Int.fract (j * α)) ⟨ht, ht1⟩)]
  · -- Beyond `t = 1` the left side is negative, since at most `N` points are counted.
    have hF : (F.card : ℝ) ≤ N := by exact_mod_cast (card_filter_le _ _).trans_eq (card_fin N)
    nlinarith [starDiscrepancy_nonneg (fun j : Fin N ↦ Int.fract (j * α)), N.cast_nonneg (α := ℝ)]

private theorem goldenRatio_mem_Icc : goldenRatio ∈ Set.Icc (1.61803395 : ℝ) 1.618034 := by
  simp only [goldenRatio, Set.mem_Icc]
  constructor <;> linarith [sqrt_five_gt_d7, sqrt_five_lt_d6]

private theorem sqrt_two_mem_Icc : √2 ∈ Set.Icc (1.414213 : ℝ) 1.414214 :=
  ⟨sqrt_two_gt_d6.le, sqrt_two_lt_d6.le⟩

/-! ### One block at a convergent denominator

The block of the first `q₅ = 8` points of the golden rotation has `8 D*₈ ≈ 1.390`, and the
block of the first `q₃ = 12` points of the rotation by `√2` has `12 D*₁₂ ≈ 1.324`. Both exceed
the bound `1` of `q_k` equally spaced points; both are below `1 + q_k / q_{k+1}`. -/

example : 1.39 < 8 * starDiscrepancy (fun j : Fin 8 ↦ Int.fract (j * goldenRatio)) ∧
    8 * starDiscrepancy (fun j : Fin 8 ↦ Int.fract (j * goldenRatio)) < 1 + 8 / 13 := by
  constructor
  · have h := card_sub_mul_le_mul_starDiscrepancy_fract (N := 8) goldenRatio_mem_Icc
      (t := 0.32624) (by norm_num) {0, 2, 5, 7}
      (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)
    norm_num at h
    linarith
  · have h := goldenRatio.convDen_mul_starDiscrepancy_block_lt
      (goldenRatio_irrational.not_of_terminatedAt (5 + 1)) 0
    have h5 : goldenRatio.convDen 5 = 8 := by simp [Real.convDen_goldenRatio, Nat.fib_add_two]
    have h6 : goldenRatio.convDen (5 + 1) = 13 := by
      simp [Real.convDen_goldenRatio, Nat.fib_add_two]
    rw [h5, h6] at h
    simpa only [zero_add, Nat.cast_ofNat] using h

example : 1.323 < 12 * starDiscrepancy (fun j : Fin 12 ↦ Int.fract (j * √2)) ∧
    12 * starDiscrepancy (fun j : Fin 12 ↦ Int.fract (j * √2)) < 1 + 12 / 29 := by
  obtain ⟨-, -, h3, h4, -⟩ := SqrtTwoRotationExamples.convDen_convNum_sqrt_two_values
  constructor
  · have h := card_sub_mul_le_mul_starDiscrepancy_fract (N := 12) sqrt_two_mem_Icc
      (t := 0.5564) (by norm_num) {0, 1, 3, 5, 6, 8, 10, 11}
      (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)
    norm_num at h
    linarith
  · have h := (√2).convDen_mul_starDiscrepancy_block_lt
      (irrational_sqrt_two.not_of_terminatedAt (3 + 1)) 0
    rw [h3, h4] at h
    simpa only [zero_add, Nat.cast_ofNat] using h

/-! ### The digit bound

The Ostrowski representation of `100` for the golden ratio is `100 = 89 + 8 + 3`, with digits
`1` at `k = 3, 5, 10`, and that of `28` for `√2` is `28 = 2 · 12 + 2 · 2`, with digits `2` at
`k = 1, 3`. In both cases the digit bound `∑ (b_k + 1)` is `6`. The lower bound
`100 D*₁₀₀(φ) > 2.077` also shows that `N D*_N(φ) ≤ 2` fails. -/

example : 2.077 < 100 * starDiscrepancy (fun j : Fin 100 ↦ Int.fract (j * goldenRatio)) ∧
    100 * starDiscrepancy (fun j : Fin 100 ↦ Int.fract (j * goldenRatio)) < 6 := by
  constructor
  · have h := card_sub_mul_le_mul_starDiscrepancy_fract (N := 100) goldenRatio_mem_Icc
      (t := 0.249225) (by norm_num) {0, 2, 5, 10, 13, 18, 23, 26, 31, 34, 36, 39, 44, 47, 52,
        57, 60, 65, 68, 73, 78, 81, 86, 89, 91, 94, 99}
      (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)
    norm_num at h
    linarith
  · set b : ℕ →₀ ℕ := Finsupp.single 3 1 + Finsupp.single 5 1 + Finsupp.single 10 1
    have hb : IsOstrowskiRep goldenRatio b := by
      refine isOstrowskiRep_goldenRatio_iff.mpr ⟨by simp [b], fun k ↦ ?_, fun k hk ↦ ?_⟩
      · simp only [b, add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      · simp only [b, add_apply, Finsupp.single_apply] at hk ⊢
        split_ifs at hk ⊢ <;> omega
    have hsupp : b.support = {3, 5, 10} := by
      ext k
      simp only [b, Finsupp.mem_support_iff, add_apply, Finsupp.single_apply, mem_insert,
        mem_singleton]
      split_ifs <;> omega
    have h := natCast_mul_starDiscrepancy_fract_lt hb (N := 100) (by norm_num)
      (by simp [b, Finsupp.weight_single, Real.convDen_goldenRatio, Nat.fib_add_two]) 0
    rw [hsupp] at h
    norm_num [b, Finsupp.single_apply] at h
    linarith

example : 1.42 < 28 * starDiscrepancy (fun j : Fin 28 ↦ Int.fract (j * √2)) ∧
    28 * starDiscrepancy (fun j : Fin 28 ↦ Int.fract (j * √2)) < 6 := by
  constructor
  · have h := card_sub_mul_le_mul_starDiscrepancy_fract (N := 28) sqrt_two_mem_Icc
      (t := 0.5564) (by norm_num) {0, 1, 3, 5, 6, 8, 10, 11, 13, 15, 17, 18, 20, 22, 23, 25, 27}
      (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; norm_num)
    norm_num at h
    linarith
  · obtain ⟨h1, -, h3, -⟩ := SqrtTwoRotationExamples.convDen_convNum_sqrt_two_values
    set b : ℕ →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 3 2
    have hb : IsOstrowskiRep √2 b := by
      refine (isOstrowskiRep_iff irrational_sqrt_two).mpr ⟨?_, fun k ↦ ?_, fun k hk ↦ ?_⟩
      · simp [b, partQuot_sqrt_two]
      · simp only [b, add_apply, Finsupp.single_apply, partQuot_sqrt_two]
        split_ifs <;> omega
      · simp only [b, add_apply, Finsupp.single_apply, partQuot_sqrt_two] at hk ⊢
        split_ifs at hk ⊢ <;> omega
    have hsupp : b.support = {1, 3} := by
      ext k
      simp only [b, Finsupp.mem_support_iff, add_apply, Finsupp.single_apply, mem_insert,
        mem_singleton]
      split_ifs <;> omega
    have h := natCast_mul_starDiscrepancy_fract_lt hb (N := 28) (by norm_num)
      (by simp [b, Finsupp.weight_single, h1, h3]) 0
    rw [hsupp] at h
    norm_num [b, Finsupp.single_apply] at h
    linarith

/-- For the rotation by `√2` and `N = 1`, the Ostrowski representation of `1` is the single
digit `1` at `k = 0`, so its digit sum is `1`, while `1 · D*₁ = 1`. Hence the digit sum alone
does not bound `N D*_N` strictly. -/
example : IsOstrowskiRep √2 (Finsupp.single 0 1) ∧
    Finsupp.weight (√2).convDen (Finsupp.single 0 1) = 1 ∧
    ∑ k ∈ (Finsupp.single 0 1 : ℕ →₀ ℕ).support, ((Finsupp.single 0 1 : ℕ →₀ ℕ) k : ℝ) ≤
      1 * starDiscrepancy (fun j : Fin 1 ↦ Int.fract (j * √2)) := by
  refine ⟨(isOstrowskiRep_iff irrational_sqrt_two).mpr ⟨?_, fun k ↦ ?_, fun k hk ↦ ?_⟩,
    by simp [Finsupp.weight_single], ?_⟩
  · simp [partQuot_sqrt_two]
  · simp [partQuot_sqrt_two]
  · simp [partQuot_sqrt_two] at hk
  · simpa using one_le_mul_starDiscrepancy (fun j : Fin 1 ↦ Int.fract (j * √2)) (i := 0)
      (by simp)

end TauCeti.RotationDiscrepancyExamples
