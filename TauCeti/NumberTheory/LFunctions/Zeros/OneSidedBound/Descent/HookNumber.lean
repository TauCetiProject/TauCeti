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

/-!
# The hook number of the diagram `μ⁻` of a descent pair

The `j`-th descent pair of admissible data `D` has, at the infinite place `τ`, the diagram
`μ⁻(τ) = D.diagramMinus j τ` with `k⁻(τ, h) = colsMinusAt j τ h` columns of height `h`. Its columns
have height at most the rank `r = 3 ^ e'` of `W_j` (`AdmissibleData.colLen_diagramMinus_le`), and
it has at most `r (6 r) (2 r ^ 8)` boxes (`AdmissibleData.card_diagramMinus_le`), since each count
is at most the gap `2 r ^ 8` of the target row (`AdmissibleData.colsMinusAt_le`).

So the hook number `hk` of `μ⁻`, the product over the places of the hook numbers in a rank
`N ≥ r`, is at most `exp (x ^ 999)` (`AdmissibleData.hookNumberMinus_le`), and so is the number of
tableau coordinates of `μ⁻` in a rank `N ≤ 6 r`
(`AdmissibleData.card_tableaux_diagramMinus_le`).
For the gluing map of Norms 7.2, `N` is the rank of `V°`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.hookNumberMinus_le`: `hk ≤ exp (x ^ 999)`.
* `TauCeti.OneSidedBound.AdmissibleData.card_tableaux_diagramMinus_le`: at most `exp (x ^ 999)`
  tableau coordinates.

## Attribution

Adapted from `New.Rows.hookNumberMinus_le`, `New.Rows.card_columnFilling_colsMinus_le` and
`New.Rows.sum_mul_colsMinus_le` in `src/New/OneLift/ComparisonOperator/GluingMaps.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the
rank is that of `V°` and the boxes are counted by heights; here the rank is a parameter and the
boxes by rows.
-/

public noncomputable section

open NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The diagram `μ⁻ = μ⁻(τ)` of the `j`-th descent pair at `τ`: `D.colsMinusAt j τ h` columns of
height `h`, for `0 < h < r + t`. -/
def diagramMinus (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) : YoungDiagram :=
  YoungDiagram.ofColCounts (3 ^ D.e' + 5 * 3 ^ D.e') (D.colsMinusAt j τ)

/-- The columns of `μ⁻` have height at most `r`. -/
theorem colLen_diagramMinus_le (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) :
    (D.diagramMinus j τ).colLen 0 ≤ 3 ^ D.e' := by
  by_contra h
  have hmem : (3 ^ D.e', 0) ∈ D.diagramMinus j τ :=
    YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h)
  rw [YoungDiagram.mem_iff_lt_rowLen, diagramMinus, YoungDiagram.rowLen_ofColCounts,
    Finset.sum_eq_zero fun h hh ↦ D.colsMinusAt_eq_zero_of_le j τ (Finset.mem_Ioo.1 hh).1.le]
    at hmem
  exact lt_irrefl 0 hmem

/-- The diagram `μ⁻` has at most `r * (n * 2 r ^ 8)` boxes, `n = r + t`. -/
theorem card_diagramMinus_le (j : ℕ) (τ : InfinitePlace (P.hostField (22 * D.e))) :
    (D.diagramMinus j τ).card ≤
      3 ^ D.e' * ((3 ^ D.e' + 5 * 3 ^ D.e') * (2 * (3 ^ D.e') ^ 8)) := by
  rw [YoungDiagram.card_eq_sum_range_rowLen _ (D.colLen_diagramMinus_le j τ)]
  calc ∑ i ∈ Finset.range (3 ^ D.e'), (D.diagramMinus j τ).rowLen i
      ≤ ∑ _i ∈ Finset.range (3 ^ D.e'), (3 ^ D.e' + 5 * 3 ^ D.e') * (2 * (3 ^ D.e') ^ 8) :=
        Finset.sum_le_sum fun i _ ↦ ?_
    _ = _ := by simp
  rw [diagramMinus, YoungDiagram.rowLen_ofColCounts]
  refine (Finset.sum_le_card_nsmul _ _ _ fun h _ ↦ D.colsMinusAt_le j τ h).trans ?_
  rw [Nat.card_Ioo, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The hook number `hk` of `μ⁻` in a rank `N ≥ r`, for instance the rank of `V°`: the product
over the infinite places of the hook numbers of the diagrams `μ⁻(τ)` in rank `N`. -/
def hookNumberMinus (j : ℕ) {N : ℕ} (hN : 3 ^ D.e' ≤ N) : ℤ :=
  ∏ τ, DualWeylModule.hookNumber ℤ (D.diagramMinus j τ) ((D.colLen_diagramMinus_le j τ).trans hN)
    ((D.colLen_diagramMinus_le j τ).trans hN)

/-- The hook number of `μ⁻` is nonzero. -/
theorem hookNumberMinus_ne_zero (j : ℕ) {N : ℕ} (hN : 3 ^ D.e' ≤ N) :
    D.hookNumberMinus j hN ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ ↦ DualWeylModule.hookNumber_ne_zero _ _

/-- **The hook number of `μ⁻` is small** (Norms 7.2 (c)): `hk ≤ exp (x ^ 999)`, in every rank
`N ≥ r`. -/
theorem hookNumberMinus_le (j : ℕ) {N : ℕ} (hN : 3 ^ D.e' ≤ N) :
    (D.hookNumberMinus j hN : ℝ) ≤ Real.exp ((x : ℝ) ^ 999) := by
  set n := 3 ^ D.e' + 5 * 3 ^ D.e' with hndef
  set L := 3 ^ D.e' * (n * (2 * (3 ^ D.e') ^ 8)) with hLdef
  set c := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
  have hτ (τ : InfinitePlace (P.hostField (22 * D.e))) :
      DualWeylModule.hookNumber ℤ (D.diagramMinus j τ) ((D.colLen_diagramMinus_le j τ).trans hN)
        ((D.colLen_diagramMinus_le j τ).trans hN) ≤ ((L : ℤ) ^ L) ^ 3 := by
    rw [DualWeylModule.hookNumber_def]
    exact DualWeylModule.jetPairing_bideterminant_self_le_pow_three ℤ _ _ _
      (D.card_diagramMinus_le j τ)
  have hpos (τ : InfinitePlace (P.hostField (22 * D.e))) :
      0 ≤ DualWeylModule.hookNumber ℤ (D.diagramMinus j τ)
        ((D.colLen_diagramMinus_le j τ).trans hN) ((D.colLen_diagramMinus_le j τ).trans hN) := by
    rw [DualWeylModule.hookNumber_def]
    exact (DualWeylModule.jetPairing_bideterminant_highestWeight_pos ℤ _ _ _).le
  have hprod : D.hookNumberMinus j hN ≤ (((L : ℤ) ^ L) ^ 3) ^ c := by
    refine (Finset.prod_le_prod₀ (fun τ _ ↦ hpos τ) fun τ _ ↦ hτ τ).trans ?_
    rw [Finset.prod_const, Finset.card_univ]
  -- the size: `3 c L ^ 2 ≤ x ^ 999`
  have hsize : 3 * c * (L * L) ≤ x ^ 999 := by
    have hr : 3 ^ D.e' ≤ 3 * x ^ 5 := D.rank_mem.2
    have hg : (3 ^ D.e') ^ 8 ≤ x ^ 41 := D.halfGap_le_pow_forty_one
    have hc : c ≤ x ^ 12 := by exact_mod_cast D.host_place_count_le
    have hx : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
    have hL : L ≤ 108 * x ^ 51 := calc
      L ≤ (3 * x ^ 5) * ((3 * x ^ 5 + 5 * (3 * x ^ 5)) * (2 * x ^ 41)) := by
        rw [hLdef, hndef]
        gcongr
      _ = 108 * x ^ 51 := by ring
    have hx999 : x ^ 130 ≤ x ^ 999 := pow_le_pow_right₀ (by omega : 1 ≤ x) (by norm_num)
    refine le_trans ?_ hx999
    calc 3 * c * (L * L) ≤ 3 * x ^ 12 * ((108 * x ^ 51) * (108 * x ^ 51)) := by gcongr
      _ = 34992 * x ^ 114 := by ring
      _ ≤ x ^ 16 * x ^ 114 := by
        gcongr
        exact (by norm_num : 34992 ≤ 2 ^ 16).trans (Nat.pow_le_pow_left (by omega) 16)
      _ = x ^ 130 := by ring
  calc (D.hookNumberMinus j hN : ℝ) ≤ (((L : ℝ) ^ L) ^ 3) ^ c := by exact_mod_cast hprod
    _ ≤ Real.exp (3 * c * (L * L)) := by
        refine Real.le_exp_of_log_le ?_
        rw [Real.log_pow, Real.log_pow, Real.log_pow]
        have hlog := Real.log_le_self (Nat.cast_nonneg (α := ℝ) L)
        have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
        have h1 := mul_le_mul_of_nonneg_left hlog hL
        have h2 := mul_le_mul_of_nonneg_left h1 hc
        push_cast
        linarith
    _ ≤ Real.exp ((x : ℝ) ^ 999) := Real.exp_le_exp.2 (by exact_mod_cast hsize)

/-- The number of tableau coordinates of `μ⁻` in a rank `N ≤ 6 r`, for instance the rank of `V°`
(tuples over the infinite places of bounded semistandard tableaux of shape `μ⁻(τ)` with entries
below `N`), is at most `exp (x ^ 999)`. -/
theorem card_tableaux_diagramMinus_le (j : ℕ) {N : ℕ} (hN : N ≤ 6 * 3 ^ D.e') :
    (Nat.card (∀ τ, BoundedSSYT N (D.diagramMinus j τ)) : ℝ) ≤ Real.exp ((x : ℝ) ^ 999) := by
  set L := 3 ^ D.e' * ((3 ^ D.e' + 5 * 3 ^ D.e') * (2 * (3 ^ D.e') ^ 8)) with hLdef
  set c := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
  have hcard : Nat.card (∀ τ, BoundedSSYT N (D.diagramMinus j τ)) ≤ ((N + 1) ^ L) ^ c := by
    rw [Nat.card_pi]
    simp only [Nat.card_eq_fintype_card]
    refine (Finset.prod_le_prod fun τ _ ↦ ((BoundedSSYT.card_le_pow N _).trans
      (Nat.pow_le_pow_left N.le_succ _)).trans
      (Nat.pow_le_pow_right N.succ_pos (D.card_diagramMinus_le j τ))).trans ?_
    rw [Finset.prod_const, Finset.card_univ]
  have hsize : c * (L * (N + 1)) ≤ x ^ 999 := by
    have h1 : 1 ≤ 3 ^ D.e' := Nat.one_le_pow _ _ (by norm_num)
    have hr : 3 ^ D.e' ≤ 3 * x ^ 5 := D.rank_mem.2
    have hg : (3 ^ D.e') ^ 8 ≤ x ^ 41 := D.halfGap_le_pow_forty_one
    have hc : c ≤ x ^ 12 := by exact_mod_cast D.host_place_count_le
    have hx : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
    have hL : L ≤ 108 * x ^ 51 := calc
      L ≤ (3 * x ^ 5) * ((3 * x ^ 5 + 5 * (3 * x ^ 5)) * (2 * x ^ 41)) := by
        rw [hLdef]
        gcongr
      _ = 108 * x ^ 51 := by ring
    have hx999 : x ^ 80 ≤ x ^ 999 := pow_le_pow_right₀ (by omega : 1 ≤ x) (by norm_num)
    refine le_trans ?_ hx999
    calc c * (L * (N + 1)) ≤ x ^ 12 * ((108 * x ^ 51) * (7 * (3 * x ^ 5))) := by gcongr; omega
      _ = 2268 * x ^ 68 := by ring
      _ ≤ x ^ 12 * x ^ 68 := by
        gcongr
        exact (by norm_num : 2268 ≤ 2 ^ 12).trans (Nat.pow_le_pow_left (by omega) 12)
      _ = x ^ 80 := by ring
  calc (Nat.card (∀ τ, BoundedSSYT N (D.diagramMinus j τ)) : ℝ) ≤ (((N + 1 : ℕ) : ℝ) ^ L) ^ c := by
        exact_mod_cast hcard
    _ ≤ Real.exp (c * (L * (N + 1 : ℕ))) := by
        refine Real.le_exp_of_log_le ?_
        rw [Real.log_pow, Real.log_pow]
        have hlog := Real.log_le_self (Nat.cast_nonneg (α := ℝ) (N + 1))
        have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
        have h1 := mul_le_mul_of_nonneg_left hlog hL
        have h2 := mul_le_mul_of_nonneg_left h1 hc
        linarith
    _ ≤ Real.exp ((x : ℝ) ^ 999) := Real.exp_le_exp.2 (by exact_mod_cast hsize)

end AdmissibleData

end TauCeti.OneSidedBound
