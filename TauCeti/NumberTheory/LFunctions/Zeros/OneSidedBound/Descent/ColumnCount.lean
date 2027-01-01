/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Pair
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LiftWeightCompatibility
public import TauCeti.Algebra.Order.BigOperators.Antitone
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Parameter
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Admissible

/-!
# Column counts of the descent pairs

The `j`-th descent pair of admissible data `D` has `k⁺(τ, i) = colsPlusAt j τ i` columns of height
`i` for the sign `1` and `k⁻(τ, i) = colsMinusAt j τ i` for the sign `-1` at the infinite place
`τ`, read off the target row `ς_τ = D.targetRow τ`. This file bounds them.

The row `ς_τ` is antitone (`AdmissibleData.antitone_targetRow`), and `k⁺(τ, i)` is the gap between
the entries `i - 1` and `i` of the row cut off below at `(t - 1) / 2 - κ_j(τ)`. These gaps
telescope, so the columns of `k⁺` of all heights number at most `ς_τ(0) - (t - 1) / 2 + κ_j(τ)`,
hence at most `κ_j(τ) + r` (`AdmissibleData.sum_descentPair_colsPlus_le`). Each `k⁻(τ, i)` is at
most the gap `2 r ^ 8` of the row (`AdmissibleData.descentPair_colsMinus_le`). Here `r = 3 ^ e'`
is the rank of `W_j`, `t = 5 r` and `κ_j = D.liftWeight j`.

These counts bound the exponent `l₁` of the gluing map of the descent pair.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.antitone_targetRow`: the target row is antitone.
* `TauCeti.OneSidedBound.AdmissibleData.sum_descentPair_colsPlus_le`: the diagram `k⁺` of the
  `j`-th descent pair has at most `κ_j(τ) + r` columns at `τ`.
* `TauCeti.OneSidedBound.AdmissibleData.descentPair_colsMinus_le`: it has at most `2 r ^ 8`
  columns of each height for the sign `-1`.
* `TauCeti.OneSidedBound.AdmissibleData.colsPlusAt_eq_zero_of_le`,
  `TauCeti.OneSidedBound.AdmissibleData.colsMinusAt_eq_zero_of_le`,
  `TauCeti.OneSidedBound.AdmissibleData.colsMinusAt_eq_zero_of_lt`: the heights where the counts
  vanish.

## Attribution

The bounds correspond to `New.Rows.colsMinus_le` in
`src/New/OneLift/ComparisonOperator/GluingMaps.lean` and `New.Rows.card_detIndex_le` in
`src/New/OneLift/ComparisonOperator/LineCoordinates.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the count
of the columns of `k⁺` goes through the index set of the determinants of the first factors; here it
is the telescoping sum of the gaps of the antitone target row
(`Antitone.sum_toNat_sub_max_le`), which gives `κ_j + r` in place of the bound there.
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The target row of `D` at each infinite place is antitone. -/
theorem antitone_targetRow (τ : InfinitePlace (P.hostField (22 * D.e))) :
    Antitone (D.targetRow τ) := by
  have h1 : 1 ≤ 3 ^ D.e' := Nat.one_le_pow _ _ (by norm_num)
  have h8 : 3 ^ D.e' ≤ (3 ^ D.e') ^ 8 := Nat.le_self_pow (by norm_num) _
  rw [show D.targetRow τ = targetParameter (3 ^ D.e' + 1 - 2 ^ D.e)
      (D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) τ)) ((3 ^ D.e') ^ 8) from
    funext (D.targetRow_def τ)]
  refine (strictAnti_targetParameter_iff.mpr ⟨by positivity, fun _ ↦ ?_⟩).antitone
  generalize (3 ^ D.e') ^ 8 = G at h8 ⊢
  generalize 3 ^ D.e' = r at h1 h8 ⊢
  generalize 2 ^ D.e = t
  omega

/-- The first entry of the target row is at most the rank `r = 3 ^ D.e'`. -/
theorem targetRow_zero_le (τ : InfinitePlace (P.hostField (22 * D.e))) :
    D.targetRow τ 0 ≤ ((3 ^ D.e' : ℕ) : ℤ) := by
  rw [targetRow_def]
  by_cases h : 0 + 1 < 3 ^ D.e' + 1 - 2 ^ D.e
  · rw [targetParameter_of_succ_lt _ _ h]
    generalize 3 ^ D.e' = r at h ⊢
    generalize 2 ^ D.e = t at h ⊢
    omega
  · rw [targetParameter_of_le_succ _ _ (by omega)]
    have h0 : (0 : ℤ) ≤ ((0 : ℕ) : ℤ) + 2 - ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℤ) := by omega
    have := mul_nonneg h0 (by positivity : (0 : ℤ) ≤ 2 * (((3 ^ D.e') ^ 8 : ℕ) : ℤ))
    have : (0 : ℤ) ≤ (D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) τ) : ℤ) := by positivity
    linarith

/-- The columns of `k⁺` of the heights `1, …, K` at `τ` number at most the first entry of the
target row minus the cut-off `c - κ_j`. -/
theorem sum_colsPlusAt_succ_le (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) (K : ℕ) :
    ∑ i ∈ Finset.range K, D.colsPlusAt j τ (i + 1) ≤
      (D.targetRow τ 0 - (((5 * 3 ^ D.e' - 1) / 2 : ℕ) -
        D.liftWeight j (P.hostPlaceEquiv (22 * D.e) τ))).toNat := by
  simp only [colsPlusAt_def, Nat.add_sub_cancel]
  refine (Finset.sum_le_sum fun i _ ↦ Int.toNat_le_toNat (by omega)).trans
    ((D.antitone_targetRow τ).sum_toNat_sub_max_le _ K)

/-- The columns of `k⁺` of the heights `1, …, K` at `τ` number at most `κ_j + r`. -/
theorem sum_colsPlusAt_succ_le_liftWeight_add (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e)))
    (K : ℕ) :
    ∑ i ∈ Finset.range K, D.colsPlusAt j τ (i + 1) ≤
      D.liftWeight j (P.hostPlaceEquiv (22 * D.e) τ) + 3 ^ D.e' := by
  refine (D.sum_colsPlusAt_succ_le j τ K).trans ?_
  have := D.targetRow_zero_le τ
  omega

/-- Far enough in the tail of the target row, the diagram `k⁺` has no columns. -/
theorem colsPlusAt_eq_zero_of_le (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) {h : ℕ}
    (hh : 3 ^ D.e' + 1 - 2 ^ D.e + j ≤ h) : D.colsPlusAt j τ h = 0 := by
  rw [colsPlusAt_def, targetRow_def, targetRow_def, D.liftWeight_eq_cutoffWeight_add]
  set κ := D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) τ)
  set g := (3 ^ D.e') ^ 8
  set k := 3 ^ D.e' + 1 - 2 ^ D.e
  set c := (5 * 3 ^ D.e' - 1) / 2
  rw [targetParameter_of_le_succ (i := h - 1) _ _ (by omega)]
  have hmax := le_max_right (targetParameter k κ g h) ((c : ℤ) - ((κ + (2 * j + 1) * g : ℕ) : ℤ))
  have hge : ((j : ℤ) + 1) * (2 * g) ≤ (((h - 1 : ℕ) : ℤ) + 2 - k) * (2 * g) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  refine Int.toNat_eq_zero.2 ?_
  push_cast at hmax ⊢
  nlinarith

/-- At each infinite place `τ` and height `i`, the number `colsMinusAt j τ i` of columns of the
diagram `k⁻` of the `j`-th descent pair is at most the gap `2 r ^ 8`. -/
theorem colsMinusAt_le (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) (i : ℕ) :
    D.colsMinusAt j τ i ≤ 2 * (3 ^ D.e') ^ 8 := by
  -- The entry `a` of the target row, cut off above at `-(κ + g) - c`, exceeds the entry `a + 1`
  -- by at most `2 g + 1`.
  have key (k κ g a c : ℕ) :
      min (targetParameter k κ g a) (-((κ + g : ℕ) : ℤ) - c) - targetParameter k κ g (a + 1) - 1 ≤
        2 * g := by
    by_cases h₁ : a + 2 < k
    · rw [targetParameter_of_succ_lt (i := a) _ _ (by omega),
        targetParameter_of_succ_lt (i := a + 1) _ _ h₁]
      have := min_le_left ((↑(k / 2) : ℤ) - 1 - a) (-((κ + g : ℕ) : ℤ) - c)
      push_cast at this ⊢
      omega
    · rw [targetParameter_of_le_succ (i := a + 1) _ _ (by omega)]
      by_cases h₂ : a + 2 = k
      · have := min_le_right (targetParameter k κ g a) (-((κ + g : ℕ) : ℤ) - c)
        have he : ((a + 1 : ℕ) : ℤ) + 2 - k = 1 := by omega
        rw [he]
        push_cast at this ⊢
        linarith
      · have := min_le_left (targetParameter k κ g a) (-((κ + g : ℕ) : ℤ) - c)
        rw [targetParameter_of_le_succ (i := a) _ _ (by omega)] at this ⊢
        push_cast at this ⊢
        linarith
  rw [colsMinusAt_def, targetRow_def, targetRow_def, D.liftWeight_eq_cutoffWeight_add]
  set κ := D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) τ)
  set g := (3 ^ D.e') ^ 8
  set k := 3 ^ D.e' + 1 - 2 ^ D.e
  set c := (5 * 3 ^ D.e' - 1) / 2
  have hw : -((κ + (2 * j + 1) * g : ℕ) : ℤ) - (c : ℤ) ≤ -((κ + g : ℕ) : ℤ) - c := by
    push_cast; nlinarith
  by_cases hi : i < 3 ^ D.e'
  · have h := key k κ g (3 ^ D.e' - i - 1) c
    rw [show 3 ^ D.e' - i - 1 + 1 = 3 ^ D.e' - i by omega] at h
    have hm := min_le_min_left (targetParameter k κ g (3 ^ D.e' - i - 1)) hw
    omega
  · rw [show 3 ^ D.e' - i - 1 = 3 ^ D.e' - i by omega]
    have := min_le_left (targetParameter k κ g (3 ^ D.e' - i))
      (-((κ + (2 * j + 1) * g : ℕ) : ℤ) - c)
    omega

/-- At heights at least the rank `r` of `W_j`, the diagram `k⁻` has no columns. -/
theorem colsMinusAt_eq_zero_of_le (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) {i : ℕ}
    (hi : 3 ^ D.e' ≤ i) : D.colsMinusAt j τ i = 0 := by
  rw [colsMinusAt_def, show 3 ^ D.e' - i - 1 = 3 ^ D.e' - i by omega]
  have := min_le_left (D.targetRow τ (3 ^ D.e' - i))
    (-(D.liftWeight j (P.hostPlaceEquiv (22 * D.e) τ) : ℤ) - ((5 * 3 ^ D.e' - 1) / 2 : ℕ))
  omega

/-- Above the negative-sign count (`2 ^ D.e < i + j`), the diagram `k⁻` has no columns. -/
theorem colsMinusAt_eq_zero_of_lt (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) {i : ℕ}
    (hi : 2 ^ D.e < i + j) : D.colsMinusAt j τ i = 0 := by
  by_cases hri : 3 ^ D.e' ≤ i
  · exact D.colsMinusAt_eq_zero_of_le j τ hri
  · have hmr : 2 ^ D.e ≤ 3 ^ D.e' := D.chainLength_le_rank
    have _ : 1 ≤ 2 ^ D.e := Nat.one_le_two_pow
    have hfar := D.targetRow_add_liftWeight_gap τ j (3 ^ D.e' - i)
    rw [ite_eq_left (by omega)] at hfar
    have htg : 5 * 3 ^ D.e' ≤ (3 ^ D.e') ^ 8 := D.five_mul_rank_le_halfGap
    rw [colsMinusAt_def, Int.toNat_eq_zero]
    have := min_le_right (D.targetRow τ (3 ^ D.e' - i - 1))
      (-(D.liftWeight j (P.hostPlaceEquiv (22 * D.e) τ) : ℤ) - ((5 * 3 ^ D.e' - 1) / 2 : ℕ))
    omega

variable [IsCMField (P.hostField (22 * D.e))] {m : ℕ}
  (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) m)

/-- The diagram `k⁺` of the `j`-th descent pair at `τ` has at most `κ_j + r` columns of height
below `K`. -/
theorem sum_descentPair_colsPlus_le (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (τ : InfinitePlace (P.hostField (22 * D.e))) (K : ℕ) :
    ∑ h ∈ Finset.range K, (D.descentPair ξ W j).colsPlus τ h ≤
      D.liftWeight j (P.hostPlaceEquiv (22 * D.e) τ) + 3 ^ D.e' := by
  have h_le (i : ℕ) : (D.descentPair ξ W j).colsPlus τ (i + 1) ≤ D.colsPlusAt j τ (i + 1) := by
    by_cases hi : i + 1 ∈ Set.Ioo 0 (3 ^ D.e' + 5 * 3 ^ D.e')
    · rw [D.descentPair_colsPlus ξ W j hi τ]
    · rw [(D.descentPair ξ W j).colsPlus_eq_zero_of_notMem τ hi]
      exact Nat.zero_le _
  have h_zero : (D.descentPair ξ W j).colsPlus τ 0 = 0 :=
    (D.descentPair ξ W j).colsPlus_eq_zero_of_notMem τ fun h ↦ (lt_irrefl 0 h.1)
  calc ∑ h ∈ Finset.range K, (D.descentPair ξ W j).colsPlus τ h
      ≤ ∑ h ∈ Finset.range (K + 1), (D.descentPair ξ W j).colsPlus τ h :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ K))
    _ = ∑ i ∈ Finset.range K, (D.descentPair ξ W j).colsPlus τ (i + 1) := by
        rw [Finset.sum_range_succ', h_zero, add_zero]
    _ ≤ ∑ i ∈ Finset.range K, D.colsPlusAt j τ (i + 1) := Finset.sum_le_sum fun i _ ↦ h_le i
    _ ≤ _ := D.sum_colsPlusAt_succ_le_liftWeight_add j τ K

/-- The diagram `k⁻` of the `j`-th descent pair has at most `2 r ^ 8` columns of each height. -/
theorem descentPair_colsMinus_le (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (τ : InfinitePlace (P.hostField (22 * D.e))) (h : ℕ) :
    (D.descentPair ξ W j).colsMinus τ h ≤ 2 * (3 ^ D.e') ^ 8 := by
  by_cases hmem : h ∈ Set.Ioo 0 (3 ^ D.e' + 5 * 3 ^ D.e')
  · rw [D.descentPair_colsMinus ξ W j hmem τ]
    exact D.colsMinusAt_le j τ h
  · rw [(D.descentPair ξ W j).colsMinus_eq_zero_of_notMem τ hmem]
    exact Nat.zero_le _

end AdmissibleData

end TauCeti.OneSidedBound
