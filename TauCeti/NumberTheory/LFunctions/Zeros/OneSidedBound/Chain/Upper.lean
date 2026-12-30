/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfColCounts
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LiftWeightCompatibility
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SourceForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Definite.Weight
public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Admissible
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# The upper definite chain of spaces, levels, weights, and forms

The composite theta lift of an admissible datum `D` passes source forms through a chain of `m`
theta lifts `U(X_0) → U(X_1) → ⋯ → U(X_m)` between standard definite unitary groups over the host
CM field `E`. Stage `j` has even rank `n_j = k + j (t + 1)`, with `k = 3 ^ D.e' + 1 - 2 ^ D.e`
and `t = 5 · 3 ^ D.e'`, and carries the row level `K_j` imposing congruence to `1` modulo the
auxiliary level factor everywhere and modulo `πN` on the last row. At `j = 0`, the weight diagram
and determinant shift are definitionally `AdmissibleData.sourceWeightDiagram` and `0`, so
`upperChainWeightRep 0` is definitionally `AdmissibleData.sourceWeightRep` and
`upperChainLevelForms 0` equals `AdmissibleData.sourceForms` as submodules of the same coinduced
representation (after identifying `upperChainLevel 0` with `AdmissibleData.sourceLevel`).

The highest weight on `X_j` at an infinite place `v` is given by the column counts
`upperChainColumnCount v h` for `h < n_j` and the determinant shift `upperChainDetShift j v`.
Between consecutive ranks `n_j` and `n_{j+1}` no column occurs, and the difference
`e_j(v) - (n_{j+1} / 2 - κ_{j+1}(v))` from the lift-character weight equals the column count at
height `n_j`, so the doubled Harish-Chandra parameters of stage `j` correspond under
`TauCeti.ParamsCorrespond` to those of stage `j + 1`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.upperChainRank`: the rank `n_j = k + j (t + 1)` of `X_j`.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainRow`: the marked last row of `X_j`.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainLevel`: the level `K_j` on `U(X_j)`.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainColumnCount`: the column multiplicities of the
  weights along the upper chain.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainDetShift`: the determinant shift `e_j(v)` of
  stage `j`.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainWeightDiagram`: the Young diagram of stage `j`.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainWeightRep`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainForms`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainLevelForms`: the coefficient representation, the
  ambient space `𝒜_j` of algebraic modular forms, and its `K_j`-invariant subspace at stage `j`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.upperChainLevel_zero`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainWeightDiagram_zero`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainDetShift_zero`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainWeightRep_zero`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainLevelForms_zero`: stage `0` agrees with the
  source level, weight, representation, and forms.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainWeightDiagram_eq_ofColCounts`: the stage-`j`
  weight diagram agrees with `YoungDiagram.ofColCounts` of `upperChainColumnCount`.
* `TauCeti.OneSidedBound.AdmissibleData.mackeySubgroup_upperChainLevel_eq_bot`,
  `TauCeti.OneSidedBound.AdmissibleData.finite_quotient_upperChainLevel`: every level `K_j` is free
  and has finitely many rational classes.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainColumnCount_eq_zero_of_mem_Ioo`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainDetShift_sub_eq_columnCount`: no column lies
  strictly between `n_j` and `n_{j+1}`, and `e_j(v) - (n_{j+1} / 2 - κ_{j+1}(v))` equals the column
  count at height `n_j`.
* `TauCeti.OneSidedBound.AdmissibleData.paramsCorrespond_upperChain_iff`: the doubled
  Harish-Chandra parameters of stage `j` correspond under `TauCeti.ParamsCorrespond` to those of
  stage `j + 1`.
* `TauCeti.OneSidedBound.AdmissibleData.mem_upperChainLevelForms_iff`,
  `TauCeti.OneSidedBound.AdmissibleData.finrank_upperChainLevelForms`: membership in and the
  dimension of the `K_j`-invariant forms at stage `j`.

## Provenance

Adapted from `New.Data.n` (`New/Reduction/Data/AdmissibleData.lean`), `New.Data.columnCount` and
`New.Data.lastEntry` (`New/UpperBound/Objects/Weights.lean`), and `New.Data.levelX`,
`New.Data.principalLevel_le_levelX`, `New.Data.isLiftWeight_columnCount` and `New.Data.FormX`
(`New/UpperBound/Objects/Columns.lean`) in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Finset Ideal Module NumberField TauCeti.DualWeylModule
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e
local notation "E" => P.hostField (22 * D.e)
local notation "k" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "step" => (5 * (3 : ℕ) ^ D.e' + 1)

/-! ### Ranks and levels of the upper chain -/

/-- The rank `n_j = k + (t + 1) j` of the `j`-th definite unitary space `X_j`, where
`k = 3 ^ D.e' + 1 - 2 ^ D.e` is the source rank and `t = 5 · 3 ^ D.e'`. -/
abbrev upperChainRank (j : ℕ) : ℕ :=
  k + step * j

/-- Unfolding lemma for `upperChainRank`. -/
theorem upperChainRank_def (j : ℕ) : D.upperChainRank j = k + step * j := (rfl)

/-- At stage `0`, the upper chain rank is the source rank `k = 3 ^ D.e' + 1 - 2 ^ D.e`. -/
@[simp] theorem upperChainRank_zero : D.upperChainRank 0 = k := (rfl)

/-- Advancing one stage adds `5 · 3 ^ D.e' + 1` to the rank. -/
theorem upperChainRank_succ (j : ℕ) :
    D.upperChainRank (j + 1) = D.upperChainRank j + step := by
  simp only [upperChainRank_def, Nat.mul_succ]
  omega

/-- Every upper chain rank is at least the source rank `k`. -/
theorem sourceRank_le_upperChainRank (j : ℕ) : k ≤ D.upperChainRank j :=
  Nat.le_add_right _ _

/-- Every upper chain rank is positive. -/
theorem upperChainRank_pos (j : ℕ) : 0 < D.upperChainRank j :=
  (Nat.zero_lt_one.trans D.one_lt_sourceRank).trans_le (D.sourceRank_le_upperChainRank j)

/-- The upper chain ranks are strictly increasing. -/
theorem upperChainRank_strictMono : StrictMono D.upperChainRank :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [upperChainRank_succ]
    omega

/-- Every upper chain rank `n_j` is even, as both `k` and `5 · 3 ^ D.e' + 1` are even. -/
theorem even_upperChainRank (j : ℕ) : Even (D.upperChainRank j) := by
  have hstep : Even step :=
    ((by decide : Odd 5).mul (by decide : Odd 3).pow).add_odd (by decide : Odd 1)
  rw [upperChainRank_def]
  exact (even_sourceRank_of_pow D.e_pos.ne').add (hstep.mul_right j)

/-- The marked row of the `j`-th definite space `X_j`: its last index. -/
def upperChainRow (j : ℕ) : Fin (D.upperChainRank j) :=
  ⟨D.upperChainRank j - 1, Nat.sub_lt (D.upperChainRank_pos j) Nat.one_pos⟩

/-- The marked row of stage `j` has index `n_j - 1`. -/
@[simp] theorem val_upperChainRow (j : ℕ) :
    (D.upperChainRow j : ℕ) = D.upperChainRank j - 1 := (rfl)

/-- At stage `0`, the marked row is `AdmissibleData.sourceRow`. -/
@[simp] theorem upperChainRow_zero : D.upperChainRow 0 = D.sourceRow := by
  ext
  have := D.chainLength_le_rank
  simp only [val_upperChainRow, upperChainRank_zero, val_sourceRow]
  omega

/-- The level `K_j` of stage `j`: the integral points of `U(X_j)` congruent to `1` modulo the
auxiliary level factor whose marked row is congruent to that of `1` modulo `πN`. -/
def upperChainLevel (j : ℕ) :
    Subgroup (finiteAdelicUnitaryGroup E (Fin (D.upperChainRank j))) :=
  rowUnitaryLevel E (span {D.auxiliaryLevelFactor}) (span {D.πN}) (D.upperChainRow j)

/-- Unfolding lemma for `upperChainLevel`. -/
theorem upperChainLevel_def (j : ℕ) : D.upperChainLevel j =
    rowUnitaryLevel E (span {D.auxiliaryLevelFactor}) (span {D.πN}) (D.upperChainRow j) := (rfl)

/-- At stage `0`, `upperChainLevel 0` is `AdmissibleData.sourceLevel`. -/
@[simp] theorem upperChainLevel_zero : D.upperChainLevel 0 = D.sourceLevel := by
  rw [upperChainLevel_def, sourceLevel_def, upperChainRow_zero]

/-- Every upper chain level `K_j` is a unitary level (integral and open). -/
theorem isUnitaryLevel_upperChainLevel (j : ℕ) : IsUnitaryLevel (D.upperChainLevel j) :=
  isUnitaryLevel_rowUnitaryLevel (D.upperChainRow j)
    (span_singleton_eq_bot.not.mpr D.auxiliaryLevelFactor_ne_zero)
    (span_singleton_eq_bot.not.mpr D.πN_ne_zero)

/-- Every upper chain level `K_j` is free: all its class stabilizers on `X_j` are trivial. -/
@[simp] theorem mackeySubgroup_upperChainLevel_eq_bot (j : ℕ)
    (g : finiteAdelicUnitaryGroup E (Fin (D.upperChainRank j))) :
    mackeySubgroup g (D.upperChainLevel j)
      (FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).finiteRationalPoints = ⊥ :=
  D.mackeySubgroup_eq_bot_of_le_principalUnitaryLevel
    (FramedHermitianSpace.standard E (Fin (D.upperChainRank j)))
    (rowUnitaryLevel_le_principalUnitaryLevel _ _ (D.upperChainRow j)) g

/-- Every upper chain level `K_j` contains the principal level of `auxiliaryLevelFactor * πN`. -/
theorem principalUnitaryLevel_le_upperChainLevel (j : ℕ) :
    principalUnitaryLevel E (Fin (D.upperChainRank j)) (span {D.auxiliaryLevelFactor * D.πN}) ≤
      D.upperChainLevel j := by
  rw [← span_singleton_mul_span_singleton]
  exact principalUnitaryLevel_mul_le_rowUnitaryLevel _ _ (D.upperChainRow j)

/-- Every upper chain level `K_j` has finitely many rational classes. -/
instance finite_quotient_upperChainLevel (j : ℕ) : Finite (DoubleCoset.Quotient
    ((FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin (D.upperChainRank j))))
    (D.upperChainLevel j)) :=
  ((D.isUnitaryLevel_upperChainLevel j).hasFiniteType_finiteRationalPoints
    (FramedHermitianSpace.standard E (Fin (D.upperChainRank j)))).finite_doubleCoset

/-! ### Weights and diagrams of the upper chain -/

/-- The column multiplicities of the highest weights along the upper chain at an infinite place `v`:
at height `1`, `x * D.b` at a-places and `0` elsewhere; at height `k`, `κ_1(v) - ⌊n_1 / 2⌋`; at
heights `h > k` with `step ∣ h - k`, `Δ - step`; and `0` elsewhere. -/
def upperChainColumnCount (v : InfinitePlace E) (h : ℕ) : ℕ :=
  if h = 1 then
    if P.hostPlaceEquiv s v ∈ D.aPlaces then x * D.b else 0
  else if h = k then
    D.liftWeight 1 (P.hostPlaceEquiv s v) - (k + step) / 2
  else if k < h ∧ step ∣ h - k then
    2 * ((3 : ℕ) ^ D.e') ^ 8 - step
  else 0

/-- Unfolding lemma for `upperChainColumnCount`. -/
theorem upperChainColumnCount_def (v : InfinitePlace E) (h : ℕ) :
    D.upperChainColumnCount v h =
      if h = 1 then
        if P.hostPlaceEquiv s v ∈ D.aPlaces then x * D.b else 0
      else if h = k then
        D.liftWeight 1 (P.hostPlaceEquiv s v) - (k + step) / 2
      else if k < h ∧ step ∣ h - k then
        2 * ((3 : ℕ) ^ D.e') ^ 8 - step
      else 0 := (rfl)

/-- No column of the upper chain weight has height strictly between `n_j` and `n_{j+1}`. -/
theorem upperChainColumnCount_eq_zero_of_mem_Ioo (j : ℕ) (v : InfinitePlace E) {h : ℕ}
    (hh : h ∈ Set.Ioo (D.upperChainRank j) (D.upperChainRank (j + 1))) :
    D.upperChainColumnCount v h = 0 := by
  obtain ⟨hlo, hhi⟩ := hh
  have hk_lt : k < h := (D.sourceRank_le_upperChainRank j).trans_lt hlo
  have h1 : h ≠ 1 := (D.one_lt_sourceRank.trans hk_lt).ne'
  have hk : h ≠ k := hk_lt.ne'
  have hndvd : ¬ step ∣ h - k := by
    rw [upperChainRank_def] at hlo
    rw [upperChainRank_succ, upperChainRank_def] at hhi
    intro ⟨q, hq⟩
    have h1q : j < q := Nat.lt_of_mul_lt_mul_left (a := step) (by omega)
    have h2q : q < j + 1 := Nat.lt_of_mul_lt_mul_left (a := step) (by
      rw [Nat.mul_succ]; omega)
    omega
  simp [upperChainColumnCount_def, h1, hk, hndvd]

/-- The determinant shift `e_j(v)` of stage `j` at an infinite place `v`: `0` at stage `0`, and
`⌊n_{j-1} / 2⌋ - κ_j(v)` for `j ≥ 1`. -/
abbrev upperChainDetShift : ℕ → InfinitePlace E → ℤ
  | 0, _ => 0
  | j + 1, v =>
    ((D.upperChainRank j / 2 : ℕ) : ℤ) - D.liftWeight (j + 1) (P.hostPlaceEquiv s v)

/-- At stage `0`, the determinant shift is `0`. -/
theorem upperChainDetShift_zero (v : InfinitePlace E) :
    D.upperChainDetShift 0 v = 0 := (rfl)

/-- At stage `j + 1`, the determinant shift is `⌊n_j / 2⌋ - κ_{j+1}(v)`. -/
theorem upperChainDetShift_succ (j : ℕ) (v : InfinitePlace E) :
    D.upperChainDetShift (j + 1) v =
      ((D.upperChainRank j / 2 : ℕ) : ℤ) - D.liftWeight (j + 1) (P.hostPlaceEquiv s v) := (rfl)

/-- The lift-weight compatibility identity for stage `j → j + 1`: subtracting the lift character
weight `⌊n_{j+1} / 2⌋ - κ_{j+1}(v)` from `e_j(v)` yields the column count at height `n_j`. -/
theorem upperChainDetShift_sub_eq_columnCount (j : ℕ) (v : InfinitePlace E) :
    D.upperChainDetShift j v -
        (((D.upperChainRank (j + 1) / 2 : ℕ) : ℤ) -
          D.liftWeight (j + 1) (P.hostPlaceEquiv s v)) =
      (D.upperChainColumnCount v (D.upperChainRank j) : ℤ) := by
  have hg : 5 * 3 ^ D.e' ≤ ((3 : ℕ) ^ D.e') ^ 8 := D.five_mul_rank_le_halfGap
  have hr : 3 ≤ 3 ^ D.e' := le_self_pow (by decide) D.e'_pos.ne'
  cases j with
  | zero =>
    have h1 : k ≠ 1 := D.one_lt_sourceRank.ne'
    have hlt := D.two_mul_sq_add_lt_liftWeight 1 (P.hostPlaceEquiv s v)
    have hsq : ((3 : ℕ) ^ D.e') ^ 8 ≤ (((3 : ℕ) ^ D.e') ^ 8) ^ 2 := Nat.le_self_pow (by decide) _
    have hk : k ≤ 3 ^ D.e' + 1 := Nat.sub_le _ _
    have hle : (k + step) / 2 ≤ D.liftWeight 1 (P.hostPlaceEquiv s v) := by omega
    simp only [upperChainRank_succ, upperChainRank_zero,
      upperChainColumnCount_def, h1, ↓reduceIte, zero_sub, neg_sub, Nat.zero_add]
    omega
  | succ j =>
    have hgt : k < D.upperChainRank (j + 1) := by
      rw [upperChainRank_def]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have h1 : D.upperChainRank (j + 1) ≠ 1 := (D.one_lt_sourceRank.trans hgt).ne'
    have hk : D.upperChainRank (j + 1) ≠ k := hgt.ne'
    have hdvd : step ∣ D.upperChainRank (j + 1) - k := by
      rw [upperChainRank_def, Nat.add_sub_cancel_left]
      exact dvd_mul_right _ _
    have hdiv : D.upperChainRank (j + 2) / 2 = D.upperChainRank j / 2 + step := by
      rw [upperChainRank_succ, upperChainRank_succ, add_assoc, ← two_mul]
      omega
    have hw : D.liftWeight (j + 2) (P.hostPlaceEquiv s v) =
        D.liftWeight (j + 1) (P.hostPlaceEquiv s v) + 2 * ((3 : ℕ) ^ D.e') ^ 8 := by
      simp only [liftWeight_def]
      ring
    have hstep : step ≤ 2 * ((3 : ℕ) ^ D.e') ^ 8 := by omega
    simp only [upperChainDetShift, upperChainColumnCount_def, h1, hk, hgt, hdvd,
      and_self, ↓reduceIte, hdiv, hw]
    omega

/-- The Young diagram of the weight on `X_j` at an infinite place `v`: `sourceWeightDiagram v` at
stage `0`, and `ThetaLift.liftDiagram` at stage `j + 1`. -/
abbrev upperChainWeightDiagram : ℕ → InfinitePlace E → YoungDiagram
  | 0, v => D.sourceWeightDiagram v
  | j + 1, v =>
    ThetaLift.liftDiagram k step j
      (if P.hostPlaceEquiv s v ∈ D.aPlaces then x * D.b else 0)
      (D.cutoffWeight (P.hostPlaceEquiv s v))
      (((3 : ℕ) ^ D.e') ^ 8)

/-- At stage `0`, the weight diagram is definitionally `AdmissibleData.sourceWeightDiagram`. -/
theorem upperChainWeightDiagram_zero (v : InfinitePlace E) :
    D.upperChainWeightDiagram 0 v = D.sourceWeightDiagram v := (rfl)

/-- At stage `j + 1`, the weight diagram is `ThetaLift.liftDiagram` for step `j`. -/
theorem upperChainWeightDiagram_succ (j : ℕ) (v : InfinitePlace E) :
    D.upperChainWeightDiagram (j + 1) v =
      ThetaLift.liftDiagram k step j
        (if P.hostPlaceEquiv s v ∈ D.aPlaces then x * D.b else 0)
        (D.cutoffWeight (P.hostPlaceEquiv s v))
        (((3 : ℕ) ^ D.e') ^ 8) := (rfl)

private theorem upperChainColumnCount_eq_liftDiagram_blocks (j : ℕ) (v : InfinitePlace E)
    {h : ℕ} (hh : h ≤ k + j * step) :
    D.upperChainColumnCount v h =
      (if h = 1 then if P.hostPlaceEquiv s v ∈ D.aPlaces then x * D.b else 0 else 0) +
      (if h = k then D.cutoffWeight (P.hostPlaceEquiv s v) + 3 * ((3 : ℕ) ^ D.e') ^ 8 -
        (k + step) / 2 else 0) +
      ∑ u ∈ range j, if h = k + (u + 1) * step then 2 * ((3 : ℕ) ^ D.e') ^ 8 - step else 0 := by
  rw [upperChainColumnCount_def]
  have h1k : 1 ≠ k := D.one_lt_sourceRank.ne
  have h1u (u : ℕ) : 1 ≠ k + (u + 1) * step := by have := D.one_lt_sourceRank; omega
  have hku (u : ℕ) : k ≠ k + (u + 1) * step := by
    have : 0 < (u + 1) * step := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  by_cases h1 : h = 1
  · subst h1; simp [h1k, h1u]
  · by_cases hk : h = k
    · subst hk
      simp only [h1, ↓reduceIte, hku, sum_const_zero, zero_add, add_zero]
      rw [D.liftWeight_eq_cutoffWeight_add]
    · by_cases hd : k < h ∧ step ∣ h - k
      · obtain ⟨hgt, q, hq⟩ := hd
        have hdvd : step ∣ h - k := ⟨q, hq⟩
        have hq_pos : 0 < q := by rcases q with _ | q <;> [omega; exact Nat.succ_pos q]
        have hq_le : q ≤ j := Nat.le_of_mul_le_mul_left
          (by rw [← hq, mul_comm step j]; omega : step * q ≤ step * j) (Nat.succ_pos _)
        have hmem : q - 1 ∈ range j := mem_range.mpr (by omega)
        have heq : h = k + (q - 1 + 1) * step := by
          rw [Nat.sub_add_cancel hq_pos, mul_comm, ← hq, Nat.add_sub_of_le hgt.le]
        simp only [h1, hk, hgt, hdvd, and_self, ↓reduceIte, zero_add]
        rw [sum_eq_single (q - 1)]
        · simp [heq]
        · intro u _ hne
          have hu : h ≠ k + (u + 1) * step := by
            intro hu
            have hmul : (q - 1 + 1) * step = (u + 1) * step := by omega
            have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hmul
            omega
          simp [hu]
        · exact fun h' ↦ (h' hmem).elim
      · simp only [h1, hk, hd, ↓reduceIte, zero_add]
        symm
        refine sum_eq_zero fun u _ ↦ ?_
        have hne : h ≠ k + (u + 1) * step := by
          intro heq
          apply hd
          refine ⟨by omega, u + 1, ?_⟩
          rw [heq, Nat.add_sub_cancel_left, mul_comm]
        simp [hne]

/-- For every stage `j`, the weight diagram is built from the column multiplicities
`upperChainColumnCount v h` for `h < n_j`. -/
theorem upperChainWeightDiagram_eq_ofColCounts (j : ℕ) (v : InfinitePlace E) :
    D.upperChainWeightDiagram j v =
      YoungDiagram.ofColCounts (D.upperChainRank j) (D.upperChainColumnCount v) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [YoungDiagram.rowLen_ofColCounts]
  cases j with
  | zero =>
    rw [upperChainWeightDiagram_zero, upperChainRank_zero, sourceWeightDiagram_def,
      YoungDiagram.rowLen_rect]
    cases i with
    | zero =>
      have h1 : 1 ∈ Ioo 0 k := mem_Ioo.mpr ⟨Nat.zero_lt_one, D.one_lt_sourceRank⟩
      rw [sum_eq_single 1]
      · simp only [upperChainColumnCount_def, ↓reduceIte, mem_aPlaces, Nat.zero_lt_one]
      · intro h hh hne
        have hlt : h < k := (mem_Ioo.mp hh).2
        simp [upperChainColumnCount_def, hne, hlt.ne, hlt.not_gt]
      · exact fun h ↦ (h h1).elim
    | succ i =>
      have hni : ¬ i + 1 < 1 := by omega
      simp only [hni, ↓reduceIte]
      symm
      refine sum_eq_zero fun h hh ↦ ?_
      obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hh
      have h1 : h ≠ 1 := by omega
      simp [upperChainColumnCount_def, h1, hhi.ne, hhi.not_gt]
  | succ j =>
    rw [upperChainWeightDiagram_succ]
    by_cases hi : i < k + j * step
    · rw [ThetaLift.rowLen_liftDiagram_eq_sum_Ioc ⟨i, hi⟩ (c := D.upperChainColumnCount v)
        (fun h hh ↦ D.upperChainColumnCount_eq_liftDiagram_blocks j v (mem_Ioc.mp hh).2)]
      refine sum_subset (fun h hh ↦ ?_) (fun h hh hnot ↦ ?_)
      · simp only [mem_Ioc, mem_Ioo, upperChainRank_def] at hh ⊢
        exact ⟨hh.1, lt_of_le_of_lt hh.2 (by rw [mul_comm, Nat.mul_succ]; omega)⟩
      · simp only [mem_Ioc, mem_Ioo, upperChainRank_def] at hh hnot
        refine D.upperChainColumnCount_eq_zero_of_mem_Ioo j v ⟨?_, hh.2⟩
        rw [upperChainRank_def, mul_comm]
        omega
    · rw [ThetaLift.rowLen_liftDiagram_eq_zero (le_of_not_gt hi)]
      symm
      refine sum_eq_zero fun h hh ↦
        D.upperChainColumnCount_eq_zero_of_mem_Ioo j v ⟨?_, (mem_Ioo.mp hh).2⟩
      have hlo := (mem_Ioo.mp hh).1
      rw [upperChainRank_def]
      nlinarith

/-- **Harish-Chandra weight correspondence along the upper chain.** For every stage `j`, the
doubled Harish-Chandra parameters of stage `j` in rank `n_j` correspond, under
`TauCeti.ParamsCorrespond` for the lift character shifts `e_{j+1}` and `⌊n_{j+1} / 2⌋ - κ_{j+1}`,
exactly to the doubled Harish-Chandra parameters of stage `j + 1` in rank `n_{j+1}`. -/
theorem paramsCorrespond_upperChain_iff (j : ℕ)
    {l : InfinitePlace E → Fin (D.upperChainRank j) → ℤ}
    {l' : InfinitePlace E → Fin (D.upperChainRank (j + 1)) → ℤ}
    (hl : ∀ v, IsDoubledHCParameter
      (fun h ↦ if h < D.upperChainRank j then D.upperChainColumnCount v h else 0)
      (D.upperChainDetShift j v) (l v)) :
    ParamsCorrespond (D.upperChainDetShift (j + 1))
        (fun v ↦ ((D.upperChainRank (j + 1) / 2 : ℕ) : ℤ) -
          D.liftWeight (j + 1) (P.hostPlaceEquiv s v)) l l' 1 1 ↔
      ∀ v, IsDoubledHCParameter
        (fun h ↦ if h < D.upperChainRank (j + 1) then D.upperChainColumnCount v h else 0)
        (D.upperChainDetShift (j + 1) v) (l' v) := by
  have hc : (fun v ↦ ((D.upperChainRank (j + 1) / 2 : ℕ) : ℤ) -
      D.liftWeight (j + 1) (P.hostPlaceEquiv s v)) ≤ D.upperChainDetShift j := fun v ↦ by
    have h := D.upperChainDetShift_sub_eq_columnCount j v
    linarith [Nat.cast_nonneg (α := ℤ) (D.upperChainColumnCount v (D.upperChainRank j))]
  have hlt : Fintype.card (Fin (D.upperChainRank j)) <
      Fintype.card (Fin (D.upperChainRank (j + 1))) := by
    simp only [Fintype.card_fin]
    exact D.upperChainRank_strictMono (Nat.lt_succ_self j)
  rw [paramsCorrespond_one_one_iff_of_le hc hlt hl]
  refine forall_congr' fun v ↦ ?_
  have hcol : (fun h ↦ if h < Fintype.card (Fin (D.upperChainRank j)) then
        if h < D.upperChainRank j then D.upperChainColumnCount v h else 0
      else if h = Fintype.card (Fin (D.upperChainRank j)) then
        (D.upperChainDetShift j v - (((D.upperChainRank (j + 1) / 2 : ℕ) : ℤ) -
          D.liftWeight (j + 1) (P.hostPlaceEquiv s v))).toNat
      else 0) =
      fun h ↦ if h < D.upperChainRank (j + 1) then D.upperChainColumnCount v h else 0 := by
    ext h
    simp only [Fintype.card_fin, D.upperChainDetShift_sub_eq_columnCount j v, Int.toNat_natCast]
    by_cases h1 : h < D.upperChainRank j
    · simp only [h1, ↓reduceIte, h1.trans (D.upperChainRank_strictMono (Nat.lt_succ_self j))]
    · by_cases h2 : h = D.upperChainRank j
      · subst h2
        simp only [lt_irrefl, ↓reduceIte, D.upperChainRank_strictMono (Nat.lt_succ_self j)]
      · by_cases h3 : h < D.upperChainRank (j + 1)
        · have hmem : h ∈ Set.Ioo (D.upperChainRank j) (D.upperChainRank (j + 1)) :=
            ⟨lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), h3⟩
          simp only [h1, h2, h3, ↓reduceIte, D.upperChainColumnCount_eq_zero_of_mem_Ioo j v hmem]
        · simp only [h1, h2, h3, ↓reduceIte]
  rw [hcol]

/-! ### Algebraic modular forms of the upper chain -/

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]

/-- The coefficient representation of stage `j`: the weight `(upperChainWeightDiagram j,
upperChainDetShift j)` on the Weyl coordinate space of rank `n_j`. -/
abbrev upperChainWeightRep (j : ℕ)
    [∀ v : InfinitePlace E,
      DecidableEq (BoundedSSYT (D.upperChainRank j) (D.upperChainWeightDiagram j v))] :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin (D.upperChainRank j) → ℤˣ))
      (WeylCoord (fun _ : InfinitePlace E ↦ D.upperChainRank j)
        (D.upperChainWeightDiagram j)) :=
  (P.hostCMType s).schurWeightRep (D.upperChainRank j)
    (D.upperChainWeightDiagram j) (D.upperChainDetShift j)

/-- At stage `0`, the coefficient representation is definitionally
`AdmissibleData.sourceWeightRep`. -/
theorem upperChainWeightRep_zero
    [∀ v : InfinitePlace E,
      DecidableEq (BoundedSSYT (D.upperChainRank 0) (D.upperChainWeightDiagram 0 v))] :
    D.upperChainWeightRep 0 = D.sourceWeightRep := (rfl)

/-- The **ambient algebraic modular forms of stage `j`** (`𝒜_j`) on the standard definite space
`X_j` of rank `n_j`: the smooth coinduced functions of weight `(upperChainWeightDiagram j,
upperChainDetShift j)`, as a subrepresentation for right translation by the finite adelic unitary
group. -/
abbrev upperChainForms (j : ℕ)
    [∀ v : InfinitePlace E,
      DecidableEq (BoundedSSYT (D.upperChainRank j) (D.upperChainWeightDiagram j v))] :
    Subrepresentation (Representation.coind
      (FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).coefficientRep
        (D.upperChainWeightRep j))) :=
  (FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).algebraicModularForms
    (D.upperChainWeightRep j)

/-- The **level-`K_j` algebraic modular forms of stage `j`** on the standard definite space `X_j`
of rank `n_j`, invariant under the level `K_j`. At `j = 0`, this equals
`AdmissibleData.sourceForms` as submodules of the same coinduced representation (see
`upperChainLevelForms_zero`). -/
abbrev upperChainLevelForms (j : ℕ)
    [∀ v : InfinitePlace E,
      DecidableEq (BoundedSSYT (D.upperChainRank j) (D.upperChainWeightDiagram j v))] :
    Submodule ℂ (Representation.coindV
      (FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).coefficientRep
        (D.upperChainWeightRep j))) :=
  (FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).algebraicModularFormsOfLevel
    (D.upperChainWeightRep j) (D.upperChainLevel j) 1

/-- At stage `0`, the level-`K_0` algebraic modular forms equal `AdmissibleData.sourceForms` as
submodules of the same coinduced representation. -/
theorem upperChainLevelForms_zero
    [∀ v : InfinitePlace E,
      DecidableEq (BoundedSSYT (D.upperChainRank 0) (D.upperChainWeightDiagram 0 v))] :
    D.upperChainLevelForms 0 = D.sourceForms := by
  rw [upperChainLevelForms, sourceForms, upperChainLevel_zero]
  rfl

/-- Membership in `upperChainLevelForms j` is invariance under right translation by `K_j`. -/
theorem mem_upperChainLevelForms_iff (j : ℕ)
    [∀ v : InfinitePlace E,
      DecidableEq (BoundedSSYT (D.upperChainRank j) (D.upperChainWeightDiagram j v))]
    {φ : Representation.coindV
      (FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).coefficientRep
        (D.upperChainWeightRep j))} :
    φ ∈ D.upperChainLevelForms j ↔ ∀ (u : D.upperChainLevel j) (g), φ.val (g * u) = φ.val g := by
  rw [upperChainLevelForms,
    FramedHermitianSpace.algebraicModularFormsOfLevel_one_of_isOpen _ _
      (D.isUnitaryLevel_upperChainLevel j).isOpen,
    Representation.mem_weightSpace_coind_comp_subtype_iff]
  simp only [one_apply, one_smul]

/-- The dimension of `upperChainLevelForms j` is the number of rational classes of `K_j` times the
number of tuples of bounded semistandard tableaux of the stage-`j` weight diagrams. -/
theorem finrank_upperChainLevelForms (j : ℕ)
    [∀ v : InfinitePlace E,
      DecidableEq (BoundedSSYT (D.upperChainRank j) (D.upperChainWeightDiagram j v))] :
    finrank ℂ (D.upperChainLevelForms j) =
      Nat.card (DoubleCoset.Quotient
        ((FramedHermitianSpace.standard E (Fin (D.upperChainRank j))).finiteRationalPoints :
          Set (finiteAdelicUnitaryGroup E (Fin (D.upperChainRank j))))
        (D.upperChainLevel j)) *
        Fintype.card (∀ v : InfinitePlace E,
          BoundedSSYT (D.upperChainRank j) (D.upperChainWeightDiagram j v)) := by
  rw [FramedHermitianSpace.finrank_algebraicModularFormsOfLevel_eq_natCard_mul _
      (D.upperChainWeightRep j) (D.isUnitaryLevel_upperChainLevel j).isOpen
      (D.mackeySubgroup_upperChainLevel_eq_bot j),
    (WeylCoord.toCoords _ _).finrank_eq, finrank_fintype_fun_eq_card]

end TauCeti.OneSidedBound.AdmissibleData
