/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.ColumnCount
public import TauCeti.Combinatorics.Young.OfColCounts
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.JetPairing.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Fock
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The hook number of the diagram `μ⁻` of a descent pair

Let `r = 3 ^ e'` be the rank of `W_j` and `t = 5 r`. The `j`-th descent pair of admissible data
`D` has, at the infinite place `τ`, the diagram `μ⁻(τ) = D.diagramMinus j τ` with
`k⁻(τ, h) = colsMinusAt j τ h` columns of height `h`; it is the diagram
`ThetaLift.DescentPair.minusShape` of the pair (`AdmissibleData.minusShape_descentPair`). Its
columns have height at most `r` (`AdmissibleData.colLen_zero_diagramMinus_le`), and it has at most
`r (6 r) (2 r ^ 8) ≤ 108 x ^ 51` cells (`AdmissibleData.card_diagramMinus_le_pow`), since each
count is at most the gap `2 r ^ 8` of the target row (`AdmissibleData.colsMinusAt_le`).

So the hook number `hk` of `μ⁻`, the product over the places of the hook numbers in a rank
`N ≥ r`, is positive (`AdmissibleData.hookNumberMinus_pos`) and at most `exp (x ^ 999)`
(`AdmissibleData.hookNumberMinus_le`), and the number of tableau coordinates of `μ⁻` in a rank
`N ≤ 6 r` is also at most `exp (x ^ 999)` (`AdmissibleData.card_pi_boundedSSYT_diagramMinus_le`).
These bounds control the size of the gluing map of the descent pair, where `N` is the rank of the
definite space `V°` of rank `t - 9 m - 1` that receives the second factor of the seesaw,
`m = 2 ^ e`; that rank lies between `r` and `6 r`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.minusShape_descentPair`: `μ⁻` is the diagram of `k⁻`.
* `TauCeti.OneSidedBound.AdmissibleData.hookNumberMinus_le`: `hk ≤ exp (x ^ 999)`.
* `TauCeti.OneSidedBound.AdmissibleData.card_pi_boundedSSYT_diagramMinus_le`: at most
  `exp (x ^ 999)` tableau coordinates.

## Attribution

Adapted from `New.Rows.hookNumberMinus_le`, `New.Rows.card_columnFilling_colsMinus_le` and
`New.Rows.sum_mul_colsMinus_le` in `src/New/OneLift/ComparisonOperator/GluingMaps.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the
rank is that of `V°` and the boxes are counted by heights; here the rank is a parameter and the
boxes are counted by rows.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The diagram `μ⁻ = μ⁻(τ)` of the `j`-th descent pair at `τ`: `D.colsMinusAt j τ h` columns of
height `h`, for `0 < h < r + t`. It is `ThetaLift.DescentPair.minusShape` of the pair
(`minusShape_descentPair`), without the twist and the Weil data. -/
def diagramMinus (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) : YoungDiagram :=
  YoungDiagram.ofColCounts (3 ^ D.e' + 5 * 3 ^ D.e') (D.colsMinusAt j τ)

/-- `diagramMinus` is the diagram of the column counts `colsMinusAt`. -/
theorem diagramMinus_def (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) :
    D.diagramMinus j τ = YoungDiagram.ofColCounts (3 ^ D.e' + 5 * 3 ^ D.e') (D.colsMinusAt j τ) :=
  (rfl)

/-- The row `i` of `μ⁻` has length `∑_{i < h < r + t} k⁻(τ, h)`. -/
@[simp]
theorem rowLen_diagramMinus (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) (i : ℕ) :
    (D.diagramMinus j τ).rowLen i =
      ∑ h ∈ Finset.Ioo i (3 ^ D.e' + 5 * 3 ^ D.e'), D.colsMinusAt j τ h := by
  rw [diagramMinus_def, YoungDiagram.rowLen_ofColCounts]

/-- The columns of `μ⁻` have height at most `r`. -/
theorem colLen_zero_diagramMinus_le (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) :
    (D.diagramMinus j τ).colLen 0 ≤ 3 ^ D.e' :=
  YoungDiagram.colLen_zero_ofColCounts_le fun _ hi ↦
    D.colsMinusAt_eq_zero_of_le j τ (Finset.mem_Ioo.1 hi).1.le

/-- The diagram `μ⁻` has at most `r ((r + t) (2 r ^ 8))` cells. -/
theorem card_diagramMinus_le (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) :
    (D.diagramMinus j τ).card ≤
      3 ^ D.e' * ((3 ^ D.e' + 5 * 3 ^ D.e') * (2 * (3 ^ D.e') ^ 8)) :=
  YoungDiagram.card_ofColCounts_le (D.colLen_zero_diagramMinus_le j τ) fun h _ ↦
    D.colsMinusAt_le j τ h

/-- The diagram `μ⁻` has at most `108 x ^ 51` cells. -/
theorem card_diagramMinus_le_pow (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) :
    (D.diagramMinus j τ).card ≤ 108 * x ^ 51 := by
  have hr : 3 ^ D.e' ≤ 3 * x ^ 5 := D.rank_mem.2
  have hg : (3 ^ D.e') ^ 8 ≤ x ^ 41 := D.halfGap_le_pow_forty_one
  calc (D.diagramMinus j τ).card
      ≤ 3 ^ D.e' * ((3 ^ D.e' + 5 * 3 ^ D.e') * (2 * (3 ^ D.e') ^ 8)) :=
        D.card_diagramMinus_le j τ
    _ ≤ (3 * x ^ 5) * ((3 * x ^ 5 + 5 * (3 * x ^ 5)) * (2 * x ^ 41)) := by gcongr
    _ = 108 * x ^ 51 := by ring

section DescentPair

variable [IsCMField (P.hostField (22 * D.e))] {m : ℕ}
  (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) m)

/-- The diagram `minusShape` of `k⁻` of the `j`-th descent pair is `μ⁻ = diagramMinus j`. -/
theorem minusShape_descentPair (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (τ : InfinitePlace (P.hostField (22 * D.e))) :
    (D.descentPair ξ W j).minusShape τ = D.diagramMinus j τ := by
  refine YoungDiagram.rowLen_injective (funext fun _ ↦ ?_)
  rw [ThetaLift.DescentPair.minusShape_def, YoungDiagram.rowLen_ofColCounts, rowLen_diagramMinus]
  refine Finset.sum_congr rfl fun h hh ↦ D.descentPair_colsMinus ξ W j ?_ τ
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ioo.1 hh
  exact ⟨by omega, h₂⟩

end DescentPair

/-- The hook number `hk` of `μ⁻` in a rank `N ≥ r`, for instance the rank of `V°`: the product
over the infinite places of the hook numbers of the diagrams `μ⁻(τ)` in rank `N`. -/
def hookNumberMinus (j : ℕ) {N : ℕ} (hN : 3 ^ D.e' ≤ N) : ℤ :=
  ∏ τ, DualWeylModule.hookNumber ℤ (D.diagramMinus j τ)
    ((D.colLen_zero_diagramMinus_le j τ).trans hN) ((D.colLen_zero_diagramMinus_le j τ).trans hN)

/-- `hookNumberMinus` is the product over the places of the hook numbers of `μ⁻(τ)`. -/
theorem hookNumberMinus_def (j : ℕ) {N : ℕ} (hN : 3 ^ D.e' ≤ N) :
    D.hookNumberMinus j hN =
      ∏ τ, DualWeylModule.hookNumber ℤ (D.diagramMinus j τ)
        ((D.colLen_zero_diagramMinus_le j τ).trans hN)
        ((D.colLen_zero_diagramMinus_le j τ).trans hN) :=
  (rfl)

/-- The hook number of `μ⁻` is positive. -/
theorem hookNumberMinus_pos (j : ℕ) {N : ℕ} (hN : 3 ^ D.e' ≤ N) :
    0 < D.hookNumberMinus j hN :=
  Finset.prod_pos fun _ _ ↦ DualWeylModule.hookNumber_pos _ _

/-- The hook number of `μ⁻` is nonzero. -/
theorem hookNumberMinus_ne_zero (j : ℕ) {N : ℕ} (hN : 3 ^ D.e' ≤ N) :
    D.hookNumberMinus j hN ≠ 0 :=
  (D.hookNumberMinus_pos j hN).ne'

/-- **The hook number of `μ⁻` is small**: `hk ≤ exp (x ^ 999)`, in every rank `N ≥ r`. -/
theorem hookNumberMinus_le (j : ℕ) {N : ℕ} (hN : 3 ^ D.e' ≤ N) :
    (D.hookNumberMinus j hN : ℝ) ≤ Real.exp ((x : ℝ) ^ 999) := by
  set L := 108 * x ^ 51 with hL
  set c := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
  have hprod : D.hookNumberMinus j hN ≤ (((L : ℤ) ^ L) ^ 3) ^ c := by
    rw [hookNumberMinus_def]
    refine (Finset.prod_le_prod₀ (fun τ _ ↦ (DualWeylModule.hookNumber_pos _ _).le) fun τ _ ↦
      DualWeylModule.hookNumber_le_pow_three _ _ (D.card_diagramMinus_le_pow j τ)).trans ?_
    rw [Finset.prod_const, Finset.card_univ]
  -- the size: `3 c L ^ 2 ≤ x ^ 999`
  have hsize : L * 3 * c * L ≤ x ^ 999 := by
    have hc : c ≤ x ^ 12 := by exact_mod_cast D.host_place_count_le
    have hx : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
    calc L * 3 * c * L ≤ 108 * x ^ 51 * 3 * x ^ 12 * (108 * x ^ 51) := by rw [hL]; gcongr
      _ = 34992 * x ^ 114 := by ring
      _ ≤ x ^ 16 * x ^ 114 := by
        gcongr
        exact (by norm_num : 34992 ≤ 2 ^ 16).trans (Nat.pow_le_pow_left (by omega) 16)
      _ = x ^ 130 := by ring
      _ ≤ x ^ 999 := pow_le_pow_right₀ (by omega) (by norm_num)
  calc (D.hookNumberMinus j hN : ℝ) ≤ (((L : ℝ) ^ L) ^ 3) ^ c := by exact_mod_cast hprod
    _ = (L : ℝ) ^ (L * 3 * c) := by rw [← pow_mul, ← pow_mul, ← mul_assoc]
    _ ≤ Real.exp (((L * 3 * c : ℕ) : ℝ) * L) := Real.pow_le_exp_mul (Nat.cast_nonneg _) _
    _ ≤ Real.exp ((x : ℝ) ^ 999) := Real.exp_le_exp.2 (by exact_mod_cast hsize)

/-- The number of tableau coordinates of `μ⁻` in a rank `N ≤ 6 r`, for instance the rank of `V°`
(tuples over the infinite places of bounded semistandard tableaux of shape `μ⁻(τ)` with entries
below `N`), is at most `exp (x ^ 999)`. -/
theorem card_pi_boundedSSYT_diagramMinus_le (j : ℕ) {N : ℕ} (hN : N ≤ 6 * 3 ^ D.e') :
    (Nat.card (∀ τ, BoundedSSYT N (D.diagramMinus j τ)) : ℝ) ≤ Real.exp ((x : ℝ) ^ 999) := by
  set L := 108 * x ^ 51 with hL
  set c := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
  have hcard : Nat.card (∀ τ, BoundedSSYT N (D.diagramMinus j τ)) ≤ ((N + 1) ^ L) ^ c := by
    rw [Nat.card_pi]
    simp only [Nat.card_eq_fintype_card]
    refine (Finset.prod_le_prod fun τ _ ↦ ((BoundedSSYT.card_le_pow N _).trans
      (Nat.pow_le_pow_left N.le_succ _)).trans
      (Nat.pow_le_pow_right N.succ_pos (D.card_diagramMinus_le_pow j τ))).trans ?_
    rw [Finset.prod_const, Finset.card_univ]
  have hsize : L * c * (N + 1) ≤ x ^ 999 := by
    have h1 : 1 ≤ 3 ^ D.e' := Nat.one_le_pow _ _ (by norm_num)
    have hr : 3 ^ D.e' ≤ 3 * x ^ 5 := D.rank_mem.2
    have hc : c ≤ x ^ 12 := by exact_mod_cast D.host_place_count_le
    have hx : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
    calc L * c * (N + 1) ≤ 108 * x ^ 51 * x ^ 12 * (7 * (3 * x ^ 5)) := by
          rw [hL]; gcongr; omega
      _ = 2268 * x ^ 68 := by ring
      _ ≤ x ^ 12 * x ^ 68 := by
        gcongr
        exact (by norm_num : 2268 ≤ 2 ^ 12).trans (Nat.pow_le_pow_left (by omega) 12)
      _ = x ^ 80 := by ring
      _ ≤ x ^ 999 := pow_le_pow_right₀ (by omega) (by norm_num)
  calc (Nat.card (∀ τ, BoundedSSYT N (D.diagramMinus j τ)) : ℝ)
      ≤ (((N + 1 : ℕ) : ℝ) ^ L) ^ c := by exact_mod_cast hcard
    _ = ((N + 1 : ℕ) : ℝ) ^ (L * c) := by rw [← pow_mul]
    _ ≤ Real.exp (((L * c : ℕ) : ℝ) * (N + 1 : ℕ)) := Real.pow_le_exp_mul (Nat.cast_nonneg _) _
    _ ≤ Real.exp ((x : ℝ) ^ 999) := Real.exp_le_exp.2 (by exact_mod_cast hsize)

end TauCeti.OneSidedBound.AdmissibleData
