/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.ColumnCount
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Parameter
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Signature
import TauCeti.RepresentationTheory.DiscreteSeries.CenterSystem

/-!
# The target parameter fits the descent pairs of admissible data

Let `D` be admissible data with chain length `m = 2 ^ D.e`, target rank `r = 3 ^ D.e'`, source
rank `k = r + 1 - m`, string length `t = 5 r`, and half-gap `g = r ^ 8`. For any `j ≤ m`, twist
`ξ`, and Weil data `W`, this file computes the doubled Harish-Chandra parameter `paramV` of the
`j`-th descent pair `D.descentPair ξ W j` (`AdmissibleData.paramV_descentPair`) and proves that
the doubled target row `D.paramW` fits that descent pair (`AdmissibleData.fitsParams_descentPair`),
so in particular `D.paramW` and `(D.descentPair ξ W j).paramV` correspond at every infinite place
(`AdmissibleData.paramsCorrespond_descentPair`).

The parameter `paramV` is obtained from the step recurrence of `doubledHCParameter`: its entries
at an infinite place `τ`, up to the shift `2 (m - j + κ_j(τ) - ⌊r / 2⌋) - 1`, are the doubled
target row `2 ς_τ` together with the centered block of length `t` at `-κ_j(τ)`. Viewing `2 ς_τ`
as the stem of a one-center `TauCeti.DiscreteSeries.CenterSystem`, inserting the down center
`-κ_j(τ)` yields the block rule with gap `500 (r + (r + t)) ^ 3`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.negCount_descentPair`: the `j`-th descent pair has
  `m - j` negative signs.
* `TauCeti.OneSidedBound.AdmissibleData.card_signs_one_descentPair`: the `j`-th descent pair has
  `k + j - 1` positive signs when `j ≤ m`.
* `TauCeti.OneSidedBound.AdmissibleData.paramV_descentPair`: explicit formula for the doubled
  parameter `paramV` of `D.descentPair ξ W j`.
* `TauCeti.OneSidedBound.AdmissibleData.fitsParams_descentPair`: `D.paramW` fits
  `D.descentPair ξ W j` for `j ≤ 2 ^ D.e`.
* `TauCeti.OneSidedBound.AdmissibleData.paramsCorrespond_descentPair`: `D.paramW` and
  `(D.descentPair ξ W j).paramV` correspond for `j ≤ 2 ^ D.e`.

## Attribution

Adapted from `New.Data.hcParameter_descentPair`, `New.Data.paramsCorrespond_descentPair`, and
`New.Data.fitsParams_descentPair` in `src/New/UpperBound/Objects/Rows.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the
single-center block insertion uses `TauCeti.DiscreteSeries.CenterSystem Unit`, and `j ≤ 2 ^ D.e`
suffices without `1 ≤ j`.
-/

public noncomputable section

open Finset NumberField TauCeti.DiscreteSeries TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e
local notation "E" => P.hostField (22 * D.e)

/-- The gap between the target row and the negative lift center `-κ_j(τ)` is at least the
half-gap `r ^ 8`, positive before the sign cut `k + j - 1` and negative from it on. -/
private theorem targetRow_add_liftWeight_gap {j : ℕ} (τ : InfinitePlace E) (q : ℕ) :
    if q < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 then
      (((3 ^ D.e') ^ 8 : ℕ) : ℤ) ≤ D.targetRow τ q + D.liftWeight j (P.hostPlaceEquiv s τ)
    else
      D.targetRow τ q + D.liftWeight j (P.hostPlaceEquiv s τ) ≤ -(((3 ^ D.e') ^ 8 : ℕ) : ℤ) := by
  have hm : 1 ≤ 2 ^ D.e := Nat.one_le_two_pow
  have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  have hκ : 3 ^ D.e' ≤ D.cutoffWeight (P.hostPlaceEquiv s τ) :=
    D.rank_le_cutoffWeight (P.hostPlaceEquiv s τ)
  rw [targetRow_def, D.liftWeight_eq_cutoffWeight_add]
  set k := 3 ^ D.e' + 1 - 2 ^ D.e
  set κ := D.cutoffWeight (P.hostPlaceEquiv s τ)
  set g := (3 ^ D.e') ^ 8
  split_ifs with hq
  · by_cases hstem : q + 1 < k
    · rw [targetParameter_of_succ_lt _ _ hstem]
      have hjg : (0 : ℤ) ≤ (2 * j : ℤ) * g := by positivity
      have hkκ : (k : ℤ) ≤ κ := by exact_mod_cast (show k ≤ κ by omega)
      have _ : (q : ℤ) + 2 ≤ k := by exact_mod_cast (show q + 2 ≤ k by omega)
      have hkh : (0 : ℤ) ≤ (k : ℤ) / 2 := Int.ediv_nonneg (Nat.cast_nonneg _) (by norm_num)
      push_cast
      linarith
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        targetParameter_add_liftWeight_of_le_succ κ g j (by omega)]
      have h1 : (1 : ℤ) ≤ 2 * ((j : ℤ) - ((q : ℤ) + 2 - k)) + 1 := by omega
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg g)
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      targetParameter_add_liftWeight_of_le_succ κ g j (by omega)]
    have h1 : 2 * ((j : ℤ) - ((q : ℤ) + 2 - k)) + 1 ≤ -1 := by omega
    simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg g)

/-- On admissible data, `500 (7 r) ^ 3 + 5 r ≤ 2 r ^ 8` for `r = 3 ^ D.e'`. -/
private theorem five_hundred_mul_cube_add_le_two_mul_halfGap :
    500 * (3 ^ D.e' + (3 ^ D.e' + 5 * 3 ^ D.e')) ^ 3 + 5 * 3 ^ D.e' ≤ 2 * (3 ^ D.e') ^ 8 := by
  have hx : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
  have hm : x ≤ (2 ^ D.e) ^ 2 := D.chainLength_sq_mem.1
  have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  have hr : 81 ≤ 3 ^ D.e' := by
    by_contra h
    have : 2 ^ D.e ≤ 80 := by omega
    have : (2 ^ D.e) ^ 2 ≤ 80 ^ 2 := Nat.pow_le_pow_left this 2
    omega
  set r := 3 ^ D.e'
  have hr3 : 81 ^ 2 * r ≤ r ^ 3 := by
    calc 81 ^ 2 * r ≤ r ^ 2 * r := Nat.mul_le_mul_right r (Nat.pow_le_pow_left hr 2)
      _ = r ^ 3 := by ring
  have hr8 : 81 ^ 5 * r ^ 3 ≤ r ^ 8 := by
    calc 81 ^ 5 * r ^ 3 ≤ r ^ 5 * r ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 5)
      _ = r ^ 8 := by ring
  have h1 : 500 * (r + (r + 5 * r)) ^ 3 = 171500 * r ^ 3 := by ring
  omega

/-- On admissible data, `5 r + 1 ≤ r ^ 8` for `r = 3 ^ D.e'`. -/
private theorem five_mul_rank_add_one_le_halfGap :
    5 * 3 ^ D.e' + 1 ≤ (3 ^ D.e') ^ 8 := by
  have h1 := D.five_hundred_mul_cube_add_le_two_mul_halfGap
  have _ : 1 ≤ 3 ^ D.e' := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 5 * 3 ^ D.e' + 2 ≤ 500 * (3 ^ D.e' + (3 ^ D.e' + 5 * 3 ^ D.e')) ^ 3 := by
    have : 1 ≤ (3 ^ D.e' + (3 ^ D.e' + 5 * 3 ^ D.e')) ^ 2 := by nlinarith
    nlinarith
  omega

/-- The one-center system at `τ` for the `j`-th descent pair: stem `2 ς_τ` of rank `r` and one
down center `-κ_j(τ)` of length `t = 5 r`. -/
private def descentCenterSystem (j : ℕ) (τ : InfinitePlace E) : CenterSystem Unit where
  center _ := -(D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ)
  length _ := 5 * 3 ^ D.e'
  kind _ := .down
  stem := Finset.univ.image fun i : Fin (3 ^ D.e') ↦ 2 * D.targetRow τ i

/-- The stem of `descentCenterSystem` has cardinality `3 ^ D.e'`. -/
private theorem card_stem_descentCenterSystem (j : ℕ) (τ : InfinitePlace E) :
    #(D.descentCenterSystem j τ).stem = 3 ^ D.e' := by
  rw [descentCenterSystem, Finset.card_image_of_injective _ (fun a b h ↦
    Fin.ext ((D.strictAnti_targetRow τ).injective (by omega))), Finset.card_univ, Fintype.card_fin]

/-- `descentCenterSystem` is separated with bound `2 r ^ 8 - 5 r`. -/
private theorem isSeparated_descentCenterSystem (j : ℕ) (τ : InfinitePlace E) :
    (D.descentCenterSystem j τ).IsSeparated (2 * (3 ^ D.e') ^ 8 - 5 * 3 ^ D.e') := by
  have hcard := D.card_stem_descentCenterSystem j τ
  have hr_odd : Odd (3 ^ D.e') := Odd.pow (by decide)
  have htg : 5 * 3 ^ D.e' ≤ 2 * (3 ^ D.e') ^ 8 := by
    have := D.five_hundred_mul_cube_add_le_two_mul_halfGap; omega
  refine ⟨fun _ ↦ ?_, fun y hy ↦ ?_, fun _ y hy ↦ ?_,
    fun c c' hne ↦ absurd (Subsingleton.elim c c') hne⟩
  · rw [hcard]; exact ⟨3 * 3 ^ D.e', by dsimp [descentCenterSystem]; ring⟩
  · rw [descentCenterSystem] at hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    rw [hcard, Int.odd_iff]
    have := Nat.odd_iff.1 hr_odd
    omega
  · rw [descentCenterSystem] at hy ⊢
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    have hfar := D.targetRow_add_liftWeight_gap (j := j) τ i
    simp only [mul_neg, sub_neg_eq_add]
    have habs : (2 * ((3 ^ D.e') ^ 8 : ℕ) : ℤ) ≤
        |2 * D.targetRow τ i + 2 * (D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ)| := by
      split_ifs at hfar <;> rw [le_abs]
      · left; omega
      · right; omega
    omega

/-- `D.paramW τ` with signs `D.signsW j` is the empty-block parameter of `descentCenterSystem`. -/
private theorem isParam_paramW_descentCenterSystem (j : ℕ) (τ : InfinitePlace E) :
    (D.descentCenterSystem j τ).IsParam ∅ 1 (D.signsW j) (D.paramW τ) := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [Fintype.card_fin, CenterSystem.rank_empty, D.card_stem_descentCenterSystem]
  · simp [descentCenterSystem, CenterSystem.lowering_empty, paramW_def]
  · rw [CenterSystem.lowering_empty, Nat.cast_zero, add_zero, one_mul, CenterSystem.sign_def,
      Finset.compl_empty]
    have hflips : (D.descentCenterSystem j τ).Flips () (D.paramW τ i) ↔
        (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 ≤ (i : ℕ) := by
      rw [CenterSystem.flips_iff_of_kind_eq_down _ rfl]
      have hfar := D.targetRow_add_liftWeight_gap (j := j) τ i
      have hg : 0 < (3 ^ D.e') ^ 8 := by positivity
      simp only [descentCenterSystem, paramW_def]
      split_ifs at hfar <;> constructor <;> intro h <;> omega
    by_cases hi : (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 ≤ (i : ℕ)
    · rw [D.signsW_eq_neg_one_iff.2 hi,
        show ({c ∈ (Finset.univ : Finset Unit) |
          (D.descentCenterSystem j τ).Flips c (D.paramW τ i)}) = {()} by
            ext c; simp [hflips, hi]]
      simp
    · rw [D.signsW_eq_one_iff.2 (not_le.1 hi),
        show ({c ∈ (Finset.univ : Finset Unit) |
          (D.descentCenterSystem j τ).Flips c (D.paramW τ i)}) = ∅ by
            ext c; simp [hflips, hi]]
      simp

/-- The piecewise sequence `ℓ(u)` used to express `paramV` of the `j`-th descent pair. -/
private def targetParamShift (j : ℕ) (τ : InfinitePlace E) (u : ℕ) : ℤ :=
  let a := (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1
  if u < a then D.targetRow τ u + D.liftWeight j (P.hostPlaceEquiv s τ)
  else if u < a + 5 * 3 ^ D.e' then ((5 * 3 ^ D.e' / 2 : ℕ) : ℤ) - (u - a)
  else D.targetRow τ (u - 5 * 3 ^ D.e') + D.liftWeight j (P.hostPlaceEquiv s τ)

/-- Step identity for `targetParamShift` before the sign cut `a = k + j - 1`. -/
private theorem targetParamShift_step_of_lt {j : ℕ} (hj : j ≤ 2 ^ D.e) (τ : InfinitePlace E)
    {q : ℕ} (hqa : q < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) :
    2 * ((D.colsPlusAt j τ (q + 1) : ℤ) + D.colsMinusAt j τ (3 ^ D.e' + 5 * 3 ^ D.e' - (q + 1))) +
      2 = 2 * (D.targetParamShift j τ q - D.targetParamShift j τ (q + 1)) := by
  have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  have hm : 1 ≤ 2 ^ D.e := Nat.one_le_two_pow
  have ht_odd : (5 * 3 ^ D.e') % 2 = 1 :=
    Nat.odd_iff.1 ((by decide : Odd 5).mul (Odd.pow (by decide)))
  have ht_sub : (5 * 3 ^ D.e' - 1) / 2 = 5 * 3 ^ D.e' / 2 := by omega
  have htg : 5 * 3 ^ D.e' + 1 ≤ (3 ^ D.e') ^ 8 := D.five_mul_rank_add_one_le_halfGap
  have hfar := D.targetRow_add_liftWeight_gap (j := j) τ
  have hminus : D.colsMinusAt j τ (3 ^ D.e' + 5 * 3 ^ D.e' - (q + 1)) = 0 :=
    D.colsMinusAt_eq_zero_of_le j τ (by omega)
  have hfq := hfar q; rw [ite_eq_left hqa] at hfq
  have hfq1 := hfar (q + 1)
  have hanti : D.targetRow τ (q + 1) < D.targetRow τ q := D.strictAnti_targetRow τ q.lt_add_one
  rw [hminus, Nat.cast_zero, add_zero, colsPlusAt_def, Nat.add_sub_cancel, ht_sub]
  dsimp only [targetParamShift]
  by_cases hq1 : q + 1 < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1
  · rw [ite_eq_left hq1] at hfq1
    rw [ite_eq_left hqa, ite_eq_left hq1, max_eq_left (by omega)]
    omega
  · rw [ite_eq_right hq1] at hfq1
    have hq1_lt : q + 1 < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 + 5 * 3 ^ D.e' := by omega
    rw [ite_eq_left hqa, ite_eq_right hq1, ite_eq_left hq1_lt, max_eq_right (by omega)]
    omega

/-- Step identity for `targetParamShift` from the sign cut `a = k + j - 1` on. -/
private theorem targetParamShift_step_of_le {j : ℕ} (τ : InfinitePlace E) {q : ℕ}
    (hq : q + 1 < 3 ^ D.e' + 5 * 3 ^ D.e') (hqa : (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 ≤ q) :
    2 * ((D.colsPlusAt j τ (q + 1) : ℤ) + D.colsMinusAt j τ (3 ^ D.e' + 5 * 3 ^ D.e' - (q + 1))) +
      2 = 2 * (D.targetParamShift j τ q - D.targetParamShift j τ (q + 1)) := by
  have h2mr : 2 * 2 ^ D.e ≤ 3 ^ D.e' := D.two_mul_chainLength_le_rank
  have hm : 1 ≤ 2 ^ D.e := Nat.one_le_two_pow
  have ht_odd : (5 * 3 ^ D.e') % 2 = 1 :=
    Nat.odd_iff.1 ((by decide : Odd 5).mul (Odd.pow (by decide)))
  have ht_sub : (5 * 3 ^ D.e' - 1) / 2 = 5 * 3 ^ D.e' / 2 := by omega
  have htg : 5 * 3 ^ D.e' + 1 ≤ (3 ^ D.e') ^ 8 := D.five_mul_rank_add_one_le_halfGap
  have hfar := D.targetRow_add_liftWeight_gap (j := j) τ
  have hplus : D.colsPlusAt j τ (q + 1) = 0 := D.colsPlusAt_eq_zero_of_le j τ (by omega)
  rw [hplus, Nat.cast_zero, zero_add]
  dsimp only [targetParamShift]
  by_cases hq1 : q + 1 < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 + 5 * 3 ^ D.e'
  · have hzero : D.colsMinusAt j τ (3 ^ D.e' + 5 * 3 ^ D.e' - (q + 1)) = 0 := by
      by_cases hle : 3 ^ D.e' ≤ 3 ^ D.e' + 5 * 3 ^ D.e' - (q + 1)
      · exact D.colsMinusAt_eq_zero_of_le j τ hle
      · have hfu := hfar (3 ^ D.e' - (3 ^ D.e' + 5 * 3 ^ D.e' - (q + 1)))
        rw [ite_eq_left (by omega)] at hfu
        rw [colsMinusAt_def, Int.toNat_eq_zero]
        have := min_le_right (D.targetRow τ (3 ^ D.e' - (3 ^ D.e' + 5 * 3 ^ D.e' - (q + 1)) - 1))
          (-(D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ) - ((5 * 3 ^ D.e' - 1) / 2 : ℕ))
        omega
    rw [hzero, Nat.cast_zero, ite_eq_right (not_lt.2 hqa), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_left hq1]
    omega
  · have hidx : 3 ^ D.e' - (3 ^ D.e' + 5 * 3 ^ D.e' - (q + 1)) = q + 1 - 5 * 3 ^ D.e' := by omega
    have hidx1 : q + 1 - 5 * 3 ^ D.e' - 1 = q - 5 * 3 ^ D.e' := by omega
    rw [colsMinusAt_def, hidx, hidx1, ht_sub]
    have hfu := hfar (q + 1 - 5 * 3 ^ D.e'); rw [ite_eq_right (by omega)] at hfu
    have hfu1 := hfar (q - 5 * 3 ^ D.e')
    by_cases hqt : q < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 + 5 * 3 ^ D.e'
    · rw [ite_eq_left (by omega)] at hfu1
      rw [ite_eq_right (not_lt.2 hqa), ite_eq_left hqt, ite_eq_right (by omega),
        ite_eq_right hq1, min_eq_right (by omega)]
      omega
    · rw [ite_eq_right (by omega)] at hfu1
      rw [ite_eq_right (not_lt.2 hqa), ite_eq_right hqt, ite_eq_right (by omega),
        ite_eq_right hq1, min_eq_left (by omega)]
      have hanti : D.targetRow τ (q + 1 - 5 * 3 ^ D.e') < D.targetRow τ (q - 5 * 3 ^ D.e') :=
        D.strictAnti_targetRow τ (by omega)
      omega

section DescentPair

variable [IsCMField (P.hostField (22 * D.e))] {m : ℕ}
  (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) m)

/-- The `j`-th descent pair of `D` has `2 ^ D.e - j` negative signs. -/
theorem negCount_descentPair (W : WeilData (P.hostCMType s)) (j : ℕ) :
    (D.descentPair ξ W j).negCount = 2 ^ D.e - j := by
  rw [ThetaLift.DescentPair.negCount_def, Fintype.card_subtype,
    ← D.card_filter_descent_cut_eq_neg_one j]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, descentPair_signs,
    descentCutSign_eq_neg_one_iff]
  split_ifs with h <;> simp <;> omega

/-- The `j`-th descent pair of `D` has `(3 ^ D.e' + 1 - 2 ^ D.e) + j - 1` positive signs when
`j ≤ 2 ^ D.e`. -/
theorem card_signs_one_descentPair (W : WeilData (P.hostCMType s)) {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    Fintype.card {c // (D.descentPair ξ W j).signs c = 1} =
      (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 := by
  have hsum := (D.descentPair ξ W j).card_signs_eq_one_add_negCount
  rw [D.negCount_descentPair ξ W j, Fintype.card_fin] at hsum
  have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  omega

/-- Above the sign cut `a = k + j - 1`, the sum of the column counts of `D.descentPair ξ W j`
equals the total number of `k⁻`-columns. -/
private theorem sum_Ioo_columnWeight_descentPair (W : WeilData (P.hostCMType s)) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) (τ : InfinitePlace E) :
    ∑ i ∈ Finset.Ioo ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) (3 ^ D.e' + 5 * 3 ^ D.e'),
        (D.descentPair ξ W j).columnWeight τ i =
      ∑ i ∈ Finset.Ico 1 (3 ^ D.e' + 5 * 3 ^ D.e'), (D.descentPair ξ W j).colsMinus τ i := by
  set a := (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1
  set N := 3 ^ D.e' + 5 * 3 ^ D.e'
  have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  have hm : 1 ≤ 2 ^ D.e := Nat.one_le_two_pow
  have h1 : ∑ i ∈ Finset.Ioo a N, (D.descentPair ξ W j).columnWeight τ i =
      ∑ i ∈ Finset.Ico 1 N, (D.descentPair ξ W j).colsMinus τ (N - i) := by
    refine Finset.sum_subset_zero_on_sdiff (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · simp only [Finset.mem_Ioo, Finset.mem_Ico] at hi ⊢; omega
    · simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ioo, not_and, not_lt] at hi
      by_cases hmem : N - i ∈ Set.Ioo 0 N
      · rw [D.descentPair_colsMinus ξ W j hmem τ]
        exact D.colsMinusAt_eq_zero_of_le j τ (by omega)
      · exact (D.descentPair ξ W j).colsMinus_eq_zero_of_notMem τ hmem
    · simp only [Finset.mem_Ioo] at hi
      rw [ThetaLift.DescentPair.columnWeight_def,
        D.descentPair_colsPlus ξ W j ⟨by omega, hi.2⟩ τ,
        D.colsPlusAt_eq_zero_of_le j τ (by omega), zero_add]
  rw [h1]
  refine Finset.sum_bij (fun i _ ↦ N - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun b hb ↦ ⟨N - b, ?_, ?_⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Ico] at hi ⊢; omega
  · simp only [Finset.mem_Ico] at hi₁ hi₂; omega
  · simp only [Finset.mem_Ico] at hb ⊢; omega
  · simp only [Finset.mem_Ico] at hb; omega

/-- **Doubled parameter of the `j`-th descent pair.** For `j ≤ 2 ^ D.e` and `p < r + t`,
`paramV` at `p` is `r - 2 a + 2 ℓ(p)` where `a = k + j - 1` and `ℓ(p)` is `ς_p + κ_j` for `p < a`,
`⌊t / 2⌋ - (p - a)` for `a ≤ p < a + t`, and `ς_{p - t} + κ_j` for `a + t ≤ p`. -/
theorem paramV_descentPair (W : WeilData (P.hostCMType s)) {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (τ : InfinitePlace E) (p : Fin (3 ^ D.e' + 5 * 3 ^ D.e')) :
    (D.descentPair ξ W j).paramV τ p =
      ((3 ^ D.e' : ℕ) : ℤ) - 2 * (((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 : ℕ) : ℤ) +
        2 * (if (p : ℕ) < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 then
            D.targetRow τ p + D.liftWeight j (P.hostPlaceEquiv s τ)
          else if (p : ℕ) < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 + 5 * 3 ^ D.e' then
            ((5 * 3 ^ D.e' / 2 : ℕ) : ℤ) - ((p : ℕ) - ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 : ℕ))
          else
            D.targetRow τ ((p : ℕ) - 5 * 3 ^ D.e') + D.liftWeight j (P.hostPlaceEquiv s τ)) := by
  have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  have hm : 1 ≤ 2 ^ D.e := Nat.one_le_two_pow
  have ht_odd : (5 * 3 ^ D.e') % 2 = 1 :=
    Nat.odd_iff.1 ((by decide : Odd 5).mul (Odd.pow (by decide)))
  let a := (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1
  let f (q : ℕ) : ℤ := doubledHCParameter (3 ^ D.e' + 5 * 3 ^ D.e')
    ((D.descentPair ξ W j).columnWeight τ) ((D.descentPair ξ W j).detWeight τ) q
  let L (q : ℕ) : ℤ := ((3 ^ D.e' : ℕ) : ℤ) - 2 * a + 2 * D.targetParamShift j τ q
  have h_agree : f a = L a := by
    dsimp only [f]
    rw [doubledHCParameter_eq, ThetaLift.DescentPair.detWeight_def]
    have hsum := congrArg (Nat.cast (R := ℤ)) (D.sum_Ioo_columnWeight_descentPair ξ W hj τ)
    push_cast at hsum
    rw [hsum, neg_add_cancel, mul_zero, zero_add]
    have ha_lt : a < a + 5 * 3 ^ D.e' := by omega
    dsimp only [L, targetParamShift]
    rw [ite_eq_right (lt_irrefl _), ite_eq_left ha_lt]
    omega
  have h_step (q : ℕ) (hq : q + 1 < 3 ^ D.e' + 5 * 3 ^ D.e') :
      f q - f (q + 1) = L q - L (q + 1) := by
    have hs : 2 * ((D.colsPlusAt j τ (q + 1) : ℤ) +
        D.colsMinusAt j τ (3 ^ D.e' + 5 * 3 ^ D.e' - (q + 1))) + 2 =
        2 * (D.targetParamShift j τ q - D.targetParamShift j τ (q + 1)) :=
      if hqa : q < a then D.targetParamShift_step_of_lt hj τ hqa
      else D.targetParamShift_step_of_le τ hq (not_lt.1 hqa)
    dsimp only [f, L]
    rw [doubledHCParameter_def, doubledHCParameter_def,
      columnHighestWeight_eq_columnHighestWeight_succ_add hq,
      ThetaLift.DescentPair.columnWeight_def,
      D.descentPair_colsPlus ξ W j ⟨Nat.succ_pos _, hq⟩ τ,
      D.descentPair_colsMinus ξ W j ⟨by omega, by omega⟩ τ]
    push_cast
    linarith
  rw [(D.descentPair ξ W j).paramV_eq, columnEmbeddingWeight_apply_coe, ← doubledHCParameter_def]
  rcases le_total (p : ℕ) a with hpa | hap
  · have hsum : ∑ k ∈ Finset.range (a - p), (f (p + k) - f (p + (k + 1))) =
        ∑ k ∈ Finset.range (a - p), (L (p + k) - L (p + (k + 1))) :=
      Finset.sum_congr rfl fun k hk ↦ h_step (p + k) (by rw [Finset.mem_range] at hk; omega)
    rw [Finset.sum_range_sub' (fun k ↦ f (p + k)), Finset.sum_range_sub' (fun k ↦ L (p + k)),
      Nat.add_zero, Nat.add_sub_cancel' hpa, h_agree, sub_left_inj] at hsum
    exact hsum
  · have hsum : ∑ k ∈ Finset.range (p - a), (f (a + k) - f (a + (k + 1))) =
        ∑ k ∈ Finset.range (p - a), (L (a + k) - L (a + (k + 1))) :=
      Finset.sum_congr rfl fun k hk ↦ h_step (a + k) (by rw [Finset.mem_range] at hk; omega)
    rw [Finset.sum_range_sub' (fun k ↦ f (a + k)), Finset.sum_range_sub' (fun k ↦ L (a + k)),
      Nat.add_zero, Nat.add_sub_cancel' hap, h_agree, sub_right_inj] at hsum
    exact hsum

/-- The shifted `paramV` of `D.descentPair ξ W j` lists `2 ς_τ` and the centered block at
`-κ_j(τ)`. -/
private theorem paramV_descentPair_sub_shift (W : WeilData (P.hostCMType s)) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) (τ : InfinitePlace E) (p : Fin (3 ^ D.e' + 5 * 3 ^ D.e')) :
    (D.descentPair ξ W j).paramV τ p -
        2 * (((2 ^ D.e : ℕ) : ℤ) - j + D.liftWeight j (P.hostPlaceEquiv s τ) -
          (3 ^ D.e' / 2 : ℕ)) + 1 =
      if (p : ℕ) < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 then 2 * D.targetRow τ p
      else if (p : ℕ) < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 + 5 * 3 ^ D.e' then
        2 * -(D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ) + (5 * 3 ^ D.e' : ℕ) - 1 -
          2 * ((p : ℕ) - ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) : ℕ)
      else 2 * D.targetRow τ ((p : ℕ) - 5 * 3 ^ D.e') := by
  have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  have _ : 1 ≤ 2 ^ D.e := Nat.one_le_two_pow
  have hr_odd : (3 ^ D.e') % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  have ht_odd : (5 * 3 ^ D.e') % 2 = 1 :=
    Nat.odd_iff.1 ((by decide : Odd 5).mul (Odd.pow (by decide)))
  rw [D.paramV_descentPair ξ W hj τ p]
  split_ifs <;> omega

/-- The shifted `paramV` of `D.descentPair ξ W j` is the one-block parameter of
`descentCenterSystem`. -/
private theorem isParam_paramV_descentCenterSystem (W : WeilData (P.hostCMType s)) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) (τ : InfinitePlace E) :
    (D.descentCenterSystem j τ).IsParam (insert () ∅) 1 1
      (fun p : Fin (3 ^ D.e' + 5 * 3 ^ D.e') ↦ (D.descentPair ξ W j).paramV τ p -
        2 * (((2 ^ D.e : ℕ) : ℤ) - j + D.liftWeight j (P.hostPlaceEquiv s τ) -
          (3 ^ D.e' / 2 : ℕ))) := by
  have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  have hr_odd : (3 ^ D.e') % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  have hcard := D.card_stem_descentCenterSystem j τ
  have hlow : (D.descentCenterSystem j τ).lowering (insert () ∅) = 1 := by
    rw [CenterSystem.lowering_eq_mod_two, hcard,
      Finset.card_insert_of_notMem (Finset.notMem_empty ()),
      Finset.card_empty, zero_add, mul_one, hr_odd]
  refine ⟨?_, ?_, fun _ ↦ by
      rw [show (insert () ∅ : Finset Unit) = Finset.univ by ext ⟨⟩; simp,
        CenterSystem.sign_univ, mul_one, Pi.one_apply]⟩
  · rw [Fintype.card_fin, CenterSystem.rank_insert (K := D.descentCenterSystem j τ)
      (Finset.notMem_empty ()), CenterSystem.rank_empty, hcard]
    rfl
  · rw [hlow, CenterSystem.entries_insert, CenterSystem.entries_empty]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      mem_centeredBlock_iff_exists_lt, descentCenterSystem]
    constructor
    · rintro ⟨p, rfl⟩
      rw [Nat.cast_one, D.paramV_descentPair_sub_shift ξ W hj τ p]
      split_ifs with h1 h2
      · exact .inl ⟨⟨p, by omega⟩, rfl⟩
      · exact .inr ⟨(p : ℕ) - ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1), by omega, rfl⟩
      · exact .inl ⟨⟨(p : ℕ) - 5 * 3 ^ D.e', by omega⟩, rfl⟩
    · rintro (⟨q, rfl⟩ | ⟨b, hb, rfl⟩)
      · by_cases hqa : (q : ℕ) < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1
        · refine ⟨⟨q, by omega⟩, ?_⟩
          rw [Nat.cast_one, D.paramV_descentPair_sub_shift ξ W hj τ ⟨q, by omega⟩, ite_eq_left hqa]
        · refine ⟨⟨(q : ℕ) + 5 * 3 ^ D.e', by omega⟩, ?_⟩
          rw [Nat.cast_one,
            D.paramV_descentPair_sub_shift ξ W hj τ ⟨(q : ℕ) + 5 * 3 ^ D.e', by omega⟩,
            ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega), Nat.add_sub_cancel]
      · refine ⟨⟨(3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 + b, by omega⟩, ?_⟩
        rw [Nat.cast_one, D.paramV_descentPair_sub_shift ξ W hj τ
          ⟨(3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 + b, by omega⟩,
          ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega), Nat.add_sub_cancel_left]

/-- Block rule for `D.paramW` and `(D.descentPair ξ W j).paramV` at an infinite place `τ`. -/
private theorem isBlockRule_descentPair (W : WeilData (P.hostCMType s)) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) (τ : InfinitePlace E) :
    IsBlockRule (500 * (Fintype.card (Fin (3 ^ D.e')) + (3 ^ D.e' + 5 * 3 ^ D.e')) ^ 3)
      (D.descentPair ξ W j).signs 1 (D.descentPair ξ W j).negCount
      (((3 ^ D.e' + 5 * 3 ^ D.e') / 2 : ℕ) + (D.descentPair ξ W j).weight τ)
      (D.paramW τ) ((D.descentPair ξ W j).paramV τ) := by
  let u : ℤ := ((2 ^ D.e : ℕ) : ℤ) - j + D.liftWeight j (P.hostPlaceEquiv s τ) -
    (3 ^ D.e' / 2 : ℕ)
  have hgap : 500 * (Fintype.card (Fin (3 ^ D.e')) + (3 ^ D.e' + 5 * 3 ^ D.e')) ^ 3 ≤
      2 * (3 ^ D.e') ^ 8 - 5 * 3 ^ D.e' := by
    have := D.five_hundred_mul_cube_add_le_two_mul_halfGap
    rw [Fintype.card_fin]
    omega
  have hrule := (D.isParam_paramW_descentCenterSystem j τ).isBlockRule_insert
    (D.isSeparated_descentCenterSystem j τ) (Finset.notMem_empty ()) rfl hgap
    (D.isParam_paramV_descentCenterSystem ξ W hj τ)
  have hshifted := hrule.shift u 0
  have hneg : -(D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ) +
      (Fintype.card (Fin (3 ^ D.e')) / 2 : ℕ) + u = (D.descentPair ξ W j).negCount := by
    rw [D.negCount_descentPair ξ W j, Fintype.card_fin]
    dsimp only [u]
    omega
  have hwt : -(D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ) +
      (Fintype.card (Fin (3 ^ D.e' + 5 * 3 ^ D.e')) / 2 : ℕ) =
      ((3 ^ D.e' + 5 * 3 ^ D.e') / 2 : ℕ) + (D.descentPair ξ W j).weight τ := by
    rw [Fintype.card_fin, descentPair_weight]; omega
  simp only [descentCenterSystem, mul_zero, add_zero] at hshifted
  have hfn : (fun p : Fin (3 ^ D.e' + 5 * 3 ^ D.e') ↦
      (D.descentPair ξ W j).paramV τ p -
        2 * (((2 ^ D.e : ℕ) : ℤ) - j + D.liftWeight j (P.hostPlaceEquiv s τ) -
          (3 ^ D.e' / 2 : ℕ)) + 2 * u) = (D.descentPair ξ W j).paramV τ :=
    funext fun p ↦ sub_add_cancel _ _
  rw [hneg, hwt, hfn] at hshifted
  exact hshifted

/-- The numbering of `D.descentPair ξ W j` orders vectors of each sign by decreasing `±paramW`. -/
private theorem numbering_descentPair_eq (W : WeilData (P.hostCMType s)) (j : ℕ)
    (τ : InfinitePlace E) (c : Fin (3 ^ D.e')) :
    (D.descentPair ξ W j).numbering c = (Finset.univ.filter fun c' : Fin (3 ^ D.e') ↦
      (D.descentPair ξ W j).signs c' = (D.descentPair ξ W j).signs c ∧
        ((D.descentPair ξ W j).signs c : ℤ) * D.paramW τ c <
          ((D.descentPair ξ W j).signs c : ℤ) * D.paramW τ c').card := by
  simp only [descentPair_numbering, descentPair_signs]
  split_ifs with hc
  · have hca : (c : ℕ) < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 := D.signsW_eq_one_iff.1 hc
    conv_lhs => rw [← Fin.card_Iio c]
    congr 1
    ext c'
    simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, hc, Units.val_one,
      one_mul, D.signsW_eq_one_iff, (D.strictAnti_paramW τ).lt_iff_gt]
    exact ⟨fun h ↦ ⟨lt_trans h hca, h⟩, fun h ↦ h.2⟩
  · have hcn : D.signsW j c = -1 := by
      rcases Int.units_eq_one_or (D.signsW j c) with h | h
      · exact absurd h hc
      · exact h
    have hca : (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 ≤ (c : ℕ) := D.signsW_eq_neg_one_iff.1 hcn
    conv_lhs => rw [← Fin.card_Ioi c]
    congr 1
    ext c'
    simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, hcn, Units.val_neg,
      Units.val_one, neg_mul, one_mul, neg_lt_neg_iff, D.signsW_eq_neg_one_iff,
      (D.strictAnti_paramW τ).lt_iff_gt]
    exact ⟨fun h ↦ ⟨le_trans hca (le_of_lt h), h⟩, fun h ↦ h.2⟩

/-- **The target parameter fits the `j`-th descent pair.** For `j ≤ 2 ^ D.e`, `D.paramW` fits
`D.descentPair ξ W j`: it satisfies the block rule with `paramV`, its numbering orders the vectors
of each sign by decreasing `±paramW`, and `colsPlus`, `colsMinus` vanish above the counts of the
corresponding signs. -/
theorem fitsParams_descentPair (W : WeilData (P.hostCMType s)) {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    (D.descentPair ξ W j).FitsParams D.paramW := by
  have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
  have _ : 1 ≤ 2 ^ D.e := Nat.one_le_two_pow
  refine ⟨D.isBlockRule_descentPair ξ W hj, D.numbering_descentPair_eq ξ W j,
    fun τ i hi ↦ ?_, fun τ i hi ↦ ?_⟩
  · rw [D.card_signs_one_descentPair ξ W hj] at hi
    by_cases hmem : i ∈ Set.Ioo 0 (3 ^ D.e' + 5 * 3 ^ D.e')
    · rw [D.descentPair_colsPlus ξ W j hmem τ]
      exact D.colsPlusAt_eq_zero_of_le j τ (by omega)
    · exact (D.descentPair ξ W j).colsPlus_eq_zero_of_notMem τ hmem
  · rw [D.negCount_descentPair ξ W j] at hi
    by_cases hmem : i ∈ Set.Ioo 0 (3 ^ D.e' + 5 * 3 ^ D.e')
    · rw [D.descentPair_colsMinus ξ W j hmem τ]
      by_cases hri : 3 ^ D.e' ≤ i
      · exact D.colsMinusAt_eq_zero_of_le j τ hri
      · have hfar := D.targetRow_add_liftWeight_gap (j := j) τ (3 ^ D.e' - i)
        rw [ite_eq_left (by omega)] at hfar
        have _ : 5 * 3 ^ D.e' ≤ 2 * (3 ^ D.e') ^ 8 := by
          have := D.five_hundred_mul_cube_add_le_two_mul_halfGap; omega
        rw [colsMinusAt_def, Int.toNat_eq_zero]
        have := min_le_right (D.targetRow τ (3 ^ D.e' - i - 1))
          (-(D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ) - ((5 * 3 ^ D.e' - 1) / 2 : ℕ))
        omega
    · exact (D.descentPair ξ W j).colsMinus_eq_zero_of_notMem τ hmem

/-- **Parameter correspondence for the `j`-th descent pair.** For `j ≤ 2 ^ D.e`, `D.paramW` and
`(D.descentPair ξ W j).paramV` correspond for the weights `2 ^ D.e - j` and
`⌊(r + t) / 2⌋ - κ_j(τ)`. -/
theorem paramsCorrespond_descentPair (W : WeilData (P.hostCMType s)) {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    ParamsCorrespond (fun _ : InfinitePlace E ↦ ((2 ^ D.e - j : ℕ) : ℤ))
      (fun τ : InfinitePlace E ↦ (((3 ^ D.e' + 5 * 3 ^ D.e') / 2 : ℕ) : ℤ) -
        D.liftWeight j (P.hostPlaceEquiv s τ))
      D.paramW (D.descentPair ξ W j).paramV (D.signsW j) 1 := by
  have h := (D.fitsParams_descentPair ξ W hj).paramsCorrespond
  simpa only [D.negCount_descentPair ξ W j, descentPair_weight, descentPair_signs,
    sub_eq_add_neg] using h

end DescentPair

end TauCeti.OneSidedBound.AdmissibleData
