/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfColCounts
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LiftWeightCompatibility
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SourceForms
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Branching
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

Let `κ_j(v) = D.liftWeight j (P.hostPlaceEquiv (22 * D.e) v)` be the lift-weight parameter of the
`j`-th lift at an infinite place `v`, and let `Δ = 2 (3 ^ D.e') ^ 8` be the gap between
consecutive lift weights. The highest weight on `X_j` at `v` is given by the column counts
`upperChainColumnCount j v` (defined via `ThetaLift.definiteColumnCount` with half-increment
`(t + 1) / 2`) and the determinant shift `e_j(v) = upperChainDetShift j v`. At stage `j + 1`, no
column has height strictly above `n_j`, and the difference `e_j(v) - (⌊n_{j+1} / 2⌋ - κ_{j+1}(v))`
from the lift-character weight equals the column count at height `n_j`, so the doubled
Harish-Chandra parameters of stage `j` correspond under `TauCeti.ParamsCorrespond` to those of
stage `j + 1`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.upperChainRank`: the rank `n_j = k + j (t + 1)` of `X_j`.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainRow`: the marked last row of `X_j`.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainLevel`: the level `K_j` on `U(X_j)`.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainColumnCount`: the column multiplicities of the
  weight at stage `j`.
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
  weight diagram agrees with `YoungDiagram.ofColCounts` of `upperChainColumnCount j`.
* `TauCeti.OneSidedBound.AdmissibleData.rowLen_upperChainWeightDiagram_succ_of_lt`,
  `TauCeti.OneSidedBound.AdmissibleData.rowLen_upperChainWeightDiagram_succ_of_le`: uniform
  stage-to-stage row recursion for `upperChainWeightDiagram`.
* `TauCeti.OneSidedBound.AdmissibleData.mackeySubgroup_upperChainLevel_eq_bot`,
  `TauCeti.OneSidedBound.AdmissibleData.finite_quotient_upperChainLevel`: every level `K_j` is free
  and has finitely many rational classes.
* `TauCeti.OneSidedBound.AdmissibleData.upperChainColumnCount_one`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainColumnCount_succ_sourceRank`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainColumnCount_upperChainRank_succ`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainColumnCount_succ_eq_zero_of_gt`,
  `TauCeti.OneSidedBound.AdmissibleData.upperChainDetShift_sub_eq_columnCount`: evaluation of
  `upperChainColumnCount` at its nonzero heights, vanishing above `n_j`, and the lift-weight
  compatibility identity
  `e_j(v) - (⌊n_{j+1} / 2⌋ - κ_{j+1}(v)) = upperChainColumnCount (j + 1) v n_j`.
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
local notation "halfStep" => (5 * (3 : ℕ) ^ D.e' + 1) / 2

/-! ### Ranks and levels of the upper chain -/

private theorem two_mul_halfStep : 2 * halfStep = step := by
  have hstep : Even step :=
    ((by decide : Odd 5).mul (by decide : Odd 3).pow).add_odd (by decide : Odd 1)
  obtain ⟨m, hm⟩ := hstep
  omega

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
  have hstep : Even step := ⟨halfStep, by have := D.two_mul_halfStep; omega⟩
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

/-- The column multiplicities of the highest weight on `X_j` at an infinite place `v`, defined via
`ThetaLift.definiteColumnCount` with half-increment `(t + 1) / 2 = (5 · 3 ^ D.e' + 1) / 2` and
half-gap `(3 ^ D.e') ^ 8`: at height `1`, `x * D.b` at a-places and `0` elsewhere; for `j ≥ 1`, at
height `k = 3 ^ D.e' + 1 - 2 ^ D.e`, `κ_1(v) - ⌊n_1 / 2⌋` where
`κ_1(v) = D.liftWeight 1 (P.hostPlaceEquiv (22 * D.e) v)`; at each intermediate rank
`n_u = k + u (t + 1)` with `1 ≤ u < j`, `Δ - (t + 1)` where `Δ = 2 (3 ^ D.e') ^ 8` and
`t + 1 = 5 · 3 ^ D.e' + 1`; and `0` elsewhere. -/
def upperChainColumnCount (j : ℕ) (v : InfinitePlace E) (h : ℕ) : ℕ :=
  ThetaLift.definiteColumnCount k halfStep j
    (if P.hostPlaceEquiv s v ∈ D.aPlaces then x * D.b else 0)
    (D.liftWeight 1 (P.hostPlaceEquiv s v) - (k / 2 + halfStep))
    (2 * (((3 : ℕ) ^ D.e') ^ 8 - halfStep)) h

/-- Unfolding lemma for `upperChainColumnCount`. -/
theorem upperChainColumnCount_def (j : ℕ) (v : InfinitePlace E) (h : ℕ) :
    D.upperChainColumnCount j v h =
      ThetaLift.definiteColumnCount k halfStep j
        (if P.hostPlaceEquiv s v ∈ D.aPlaces then x * D.b else 0)
        (D.liftWeight 1 (P.hostPlaceEquiv s v) - (k / 2 + halfStep))
        (2 * (((3 : ℕ) ^ D.e') ^ 8 - halfStep)) h := (rfl)

/-- At stage `0`, only height `1` has nonzero column multiplicity. -/
@[simp] theorem upperChainColumnCount_zero (v : InfinitePlace E) (h : ℕ) :
    D.upperChainColumnCount 0 v h =
      if h = 1 then (if P.hostPlaceEquiv s v ∈ D.aPlaces then x * D.b else 0) else 0 := by
  simp [upperChainColumnCount_def, ThetaLift.definiteColumnCount_def]

/-- At height `1`, the column multiplicity at every stage is `x * D.b` at a-places and `0`
elsewhere. -/
@[simp] theorem upperChainColumnCount_one (j : ℕ) (v : InfinitePlace E) :
    D.upperChainColumnCount j v 1 =
      if P.hostPlaceEquiv s v ∈ D.aPlaces then x * D.b else 0 := by
  rw [upperChainColumnCount_def, ThetaLift.definiteColumnCount_def, ite_eq_left rfl, add_eq_left]
  refine sum_eq_zero fun u _ ↦ ite_eq_right ?_
  have := D.one_lt_sourceRank
  omega

/-- At every stage `j + 1 ≥ 1`, the column multiplicity at the source rank `k` is
`κ_1(v) - ⌊n_1 / 2⌋`, where `κ_1(v) = D.liftWeight 1 (P.hostPlaceEquiv (22 * D.e) v)`. -/
@[simp] theorem upperChainColumnCount_succ_sourceRank (j : ℕ) (v : InfinitePlace E) :
    D.upperChainColumnCount (j + 1) v k =
      D.liftWeight 1 (P.hostPlaceEquiv s v) - (k + step) / 2 := by
  rw [upperChainColumnCount_def, ThetaLift.definiteColumnCount_def,
    ite_eq_right D.one_lt_sourceRank.ne', zero_add, sum_eq_single 0]
  · simp only [zero_mul, add_zero, ↓reduceIte]
    congr 1
    have := D.two_mul_halfStep
    omega
  · intro u _ hne
    refine ite_eq_right ?_
    rw [D.two_mul_halfStep]
    have : 0 < u * step := Nat.mul_pos (Nat.pos_of_ne_zero hne) (Nat.succ_pos _)
    omega
  · exact fun hnot ↦ (hnot (mem_range.mpr (Nat.succ_pos j))).elim

/-- At stage `j`, the column multiplicity at any earlier positive-stage rank `n_{u+1}` with
`u + 1 < j` is `Δ - (t + 1) = 2 (3 ^ D.e') ^ 8 - (5 · 3 ^ D.e' + 1)`. -/
theorem upperChainColumnCount_upperChainRank_succ {u j : ℕ} (hu : u + 1 < j)
    (v : InfinitePlace E) :
    D.upperChainColumnCount j v (D.upperChainRank (u + 1)) =
      2 * ((3 : ℕ) ^ D.e') ^ 8 - step := by
  have hgt : k < D.upperChainRank (u + 1) := by
    rw [upperChainRank_def]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  rw [upperChainColumnCount_def, ThetaLift.definiteColumnCount_def,
    ite_eq_right (D.one_lt_sourceRank.trans hgt).ne', zero_add, sum_eq_single (u + 1)]
  · rw [upperChainRank_def, D.two_mul_halfStep, mul_comm step (u + 1), ite_eq_left rfl,
      ite_eq_right (Nat.succ_ne_zero u), Nat.mul_sub, D.two_mul_halfStep]
  · intro r _ hne
    refine ite_eq_right ?_
    rw [upperChainRank_def, D.two_mul_halfStep]
    intro heq
    have : (u + 1) * step = r * step := by linarith
    exact hne (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) this).symm
  · exact fun hnot ↦ (hnot (mem_range.mpr hu)).elim

/-- Advancing from stage `j` to stage `j + 1` preserves all column multiplicities strictly below
`n_j`. -/
theorem upperChainColumnCount_succ_of_lt (j : ℕ) (v : InfinitePlace E) {h : ℕ}
    (hh : h < D.upperChainRank j) :
    D.upperChainColumnCount (j + 1) v h = D.upperChainColumnCount j v h := by
  rw [upperChainColumnCount_def, upperChainColumnCount_def, ThetaLift.definiteColumnCount_def,
    ThetaLift.definiteColumnCount_def, sum_range_succ]
  congr 1
  rw [add_eq_left]
  refine ite_eq_right ?_
  rw [D.two_mul_halfStep, mul_comm j step]
  exact hh.ne

/-- At stage `j + 1`, no column has height strictly greater than `n_j`. -/
theorem upperChainColumnCount_succ_eq_zero_of_gt (j : ℕ) (v : InfinitePlace E) {h : ℕ}
    (hh : D.upperChainRank j < h) :
    D.upperChainColumnCount (j + 1) v h = 0 := by
  have hgt : k + j * (2 * halfStep) < h := by
    rw [D.two_mul_halfStep, mul_comm j step]
    exact hh
  have h1 : h ≠ 1 :=
    (D.one_lt_sourceRank.trans ((D.sourceRank_le_upperChainRank j).trans_lt hh)).ne'
  rw [upperChainColumnCount_def, ThetaLift.definiteColumnCount_of_gt_lastRank hgt, ite_eq_right h1]

/-- The determinant shift `e_j(v)` of stage `j` at an infinite place `v`: `0` at stage `0`, and
`⌊n_{j-1} / 2⌋ - κ_j(v)` for `j ≥ 1`, where
`κ_j(v) = D.liftWeight j (P.hostPlaceEquiv (22 * D.e) v)`. -/
abbrev upperChainDetShift : ℕ → InfinitePlace E → ℤ
  | 0, _ => 0
  | j + 1, v =>
    ((D.upperChainRank j / 2 : ℕ) : ℤ) - D.liftWeight (j + 1) (P.hostPlaceEquiv s v)

/-- At stage `0`, the determinant shift is `0`. -/
theorem upperChainDetShift_zero (v : InfinitePlace E) :
    D.upperChainDetShift 0 v = 0 := (rfl)

/-- At stage `j + 1`, the determinant shift is `⌊n_j / 2⌋ - κ_{j+1}(v)`, where
`κ_{j+1}(v) = D.liftWeight (j + 1) (P.hostPlaceEquiv (22 * D.e) v)`. -/
theorem upperChainDetShift_succ (j : ℕ) (v : InfinitePlace E) :
    D.upperChainDetShift (j + 1) v =
      ((D.upperChainRank j / 2 : ℕ) : ℤ) - D.liftWeight (j + 1) (P.hostPlaceEquiv s v) := (rfl)

/-- The lift-weight compatibility identity for stage `j → j + 1`: subtracting the lift character
weight `⌊n_{j+1} / 2⌋ - κ_{j+1}(v)` (where
`κ_{j+1}(v) = D.liftWeight (j + 1) (P.hostPlaceEquiv (22 * D.e) v)`) from `e_j(v)` yields the
stage-`(j + 1)` column count at height `n_j`. -/
theorem upperChainDetShift_sub_eq_columnCount (j : ℕ) (v : InfinitePlace E) :
    D.upperChainDetShift j v -
        (((D.upperChainRank (j + 1) / 2 : ℕ) : ℤ) -
          D.liftWeight (j + 1) (P.hostPlaceEquiv s v)) =
      (D.upperChainColumnCount (j + 1) v (D.upperChainRank j) : ℤ) := by
  have hg : 5 * 3 ^ D.e' ≤ ((3 : ℕ) ^ D.e') ^ 8 := D.five_mul_rank_le_halfGap
  have hr : 3 ≤ 3 ^ D.e' := le_self_pow (by decide) D.e'_pos.ne'
  cases j with
  | zero =>
    have hlt := D.two_mul_sq_add_lt_liftWeight 1 (P.hostPlaceEquiv s v)
    have hsq : ((3 : ℕ) ^ D.e') ^ 8 ≤ (((3 : ℕ) ^ D.e') ^ 8) ^ 2 := Nat.le_self_pow (by decide) _
    have hk : k ≤ 3 ^ D.e' + 1 := Nat.sub_le _ _
    have hle : (k + step) / 2 ≤ D.liftWeight 1 (P.hostPlaceEquiv s v) := by omega
    rw [upperChainRank_zero, upperChainColumnCount_succ_sourceRank, upperChainRank_succ,
      upperChainRank_zero, upperChainDetShift_zero, Nat.zero_add]
    omega
  | succ j =>
    have hdiv : D.upperChainRank (j + 2) / 2 = D.upperChainRank j / 2 + step := by
      rw [upperChainRank_succ, upperChainRank_succ, add_assoc, ← two_mul]
      omega
    have hw : D.liftWeight (j + 2) (P.hostPlaceEquiv s v) =
        D.liftWeight (j + 1) (P.hostPlaceEquiv s v) + 2 * ((3 : ℕ) ^ D.e') ^ 8 := by
      simp only [liftWeight_def]
      ring
    have hstep : step ≤ 2 * ((3 : ℕ) ^ D.e') ^ 8 := by omega
    rw [upperChainDetShift_succ,
      D.upperChainColumnCount_upperChainRank_succ (Nat.lt_succ_self (j + 1)), hdiv, hw]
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

/-- For every stage `j`, the weight diagram is built from the column multiplicities
`upperChainColumnCount j v` up to rank `n_j`. -/
theorem upperChainWeightDiagram_eq_ofColCounts (j : ℕ) (v : InfinitePlace E) :
    D.upperChainWeightDiagram j v =
      YoungDiagram.ofColCounts (D.upperChainRank j) (D.upperChainColumnCount j v) := by
  cases j with
  | zero =>
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [upperChainWeightDiagram_zero, upperChainRank_zero, sourceWeightDiagram_def,
      YoungDiagram.rowLen_rect, YoungDiagram.rowLen_ofColCounts]
    simp only [upperChainColumnCount_zero, sum_ite_eq', mem_Ioo, D.one_lt_sourceRank, and_true,
      Nat.lt_one_iff]
    split_ifs <;> simp_all [mem_aPlaces]
  | succ j =>
    have hr : 0 < k + j * (2 * halfStep) := by
      have := D.one_lt_sourceRank
      omega
    have hs : 0 < halfStep := by
      have : 1 ≤ 3 ^ D.e' := Nat.one_le_pow _ _ (by decide)
      omega
    have hdiag := ThetaLift.liftDiagram_eq_ofColCounts hr hs
      (if P.hostPlaceEquiv s v ∈ D.aPlaces then x * D.b else 0)
      (D.cutoffWeight (P.hostPlaceEquiv s v)) (((3 : ℕ) ^ D.e') ^ 8)
    rw [D.two_mul_halfStep, mul_comm (j + 1) step] at hdiag
    rw [upperChainWeightDiagram_succ, hdiag, upperChainRank_def]
    refine congrArg (YoungDiagram.ofColCounts _) (funext fun h ↦ ?_)
    rw [upperChainColumnCount_def, D.liftWeight_eq_cutoffWeight_add]

/-- Uniform stage-to-stage row recursion for `upperChainWeightDiagram`: on rows `i < n_j`,
advancing from stage `j` to stage `j + 1` adds the columns of height `n_j`. -/
theorem rowLen_upperChainWeightDiagram_succ_of_lt (j : ℕ) (v : InfinitePlace E) {i : ℕ}
    (hi : i < D.upperChainRank j) :
    (D.upperChainWeightDiagram (j + 1) v).rowLen i =
      (D.upperChainWeightDiagram j v).rowLen i +
        D.upperChainColumnCount (j + 1) v (D.upperChainRank j) := by
  rw [upperChainWeightDiagram_eq_ofColCounts, upperChainWeightDiagram_eq_ofColCounts,
    YoungDiagram.rowLen_ofColCounts, YoungDiagram.rowLen_ofColCounts]
  have hlt : D.upperChainRank j < D.upperChainRank (j + 1) :=
    D.upperChainRank_strictMono (Nat.lt_succ_self j)
  rw [← sum_subset (Ioc_subset_Ioo_right hlt) (fun h hh hout ↦ ?_),
    ← Finset.insert_right_Ioo hi, sum_insert (by simp), add_comm]
  · congr 1
    exact sum_congr rfl fun h hh ↦ D.upperChainColumnCount_succ_of_lt j v (mem_Ioo.mp hh).2
  · exact D.upperChainColumnCount_succ_eq_zero_of_gt j v
      (lt_of_not_ge fun hle ↦ hout (mem_Ioc.mpr ⟨(mem_Ioo.mp hh).1, hle⟩))

/-- At stage `j + 1`, every row at or beyond the previous rank `n_j` has length `0`. -/
theorem rowLen_upperChainWeightDiagram_succ_of_le (j : ℕ) (v : InfinitePlace E) {i : ℕ}
    (hi : D.upperChainRank j ≤ i) :
    (D.upperChainWeightDiagram (j + 1) v).rowLen i = 0 := by
  rw [upperChainWeightDiagram_succ]
  exact ThetaLift.rowLen_liftDiagram_eq_zero (by rw [upperChainRank_def, mul_comm] at hi; exact hi)
    _ _ _

/-- **Harish-Chandra weight correspondence along the upper chain.** For every stage `j`, the
doubled Harish-Chandra parameters of stage `j` in rank `n_j` correspond, under
`TauCeti.ParamsCorrespond` for the lift character shifts `e_{j+1}` and `⌊n_{j+1} / 2⌋ - κ_{j+1}`
(where `κ_{j+1}(v) = D.liftWeight (j + 1) (P.hostPlaceEquiv (22 * D.e) v)`), exactly to the
doubled Harish-Chandra parameters of stage `j + 1` in rank `n_{j+1}`. -/
theorem paramsCorrespond_upperChain_iff (j : ℕ)
    {l : InfinitePlace E → Fin (D.upperChainRank j) → ℤ}
    {l' : InfinitePlace E → Fin (D.upperChainRank (j + 1)) → ℤ}
    (hl : ∀ v, IsDoubledHCParameter (D.upperChainColumnCount j v)
      (D.upperChainDetShift j v) (l v)) :
    ParamsCorrespond (D.upperChainDetShift (j + 1))
        (fun v ↦ ((D.upperChainRank (j + 1) / 2 : ℕ) : ℤ) -
          D.liftWeight (j + 1) (P.hostPlaceEquiv s v)) l l' 1 1 ↔
      ∀ v, IsDoubledHCParameter (D.upperChainColumnCount (j + 1) v)
        (D.upperChainDetShift (j + 1) v) (l' v) := by
  have hc : (fun v ↦ ((D.upperChainRank (j + 1) / 2 : ℕ) : ℤ) -
      D.liftWeight (j + 1) (P.hostPlaceEquiv s v)) ≤ D.upperChainDetShift j := fun v ↦ by
    have h := D.upperChainDetShift_sub_eq_columnCount j v
    linarith [Nat.cast_nonneg (α := ℤ) (D.upperChainColumnCount (j + 1) v (D.upperChainRank j))]
  have hlt : Fintype.card (Fin (D.upperChainRank j)) <
      Fintype.card (Fin (D.upperChainRank (j + 1))) := by
    simp only [Fintype.card_fin]
    exact D.upperChainRank_strictMono (Nat.lt_succ_self j)
  rw [paramsCorrespond_one_one_iff_of_le hc hlt hl]
  refine forall_congr' fun v ↦ ?_
  have hκ : ∀ h < Fintype.card (Fin (D.upperChainRank (j + 1))),
      (if h < Fintype.card (Fin (D.upperChainRank j)) then D.upperChainColumnCount j v h
       else if h = Fintype.card (Fin (D.upperChainRank j)) then
         (D.upperChainDetShift j v - (((D.upperChainRank (j + 1) / 2 : ℕ) : ℤ) -
           D.liftWeight (j + 1) (P.hostPlaceEquiv s v))).toNat
       else 0) = D.upperChainColumnCount (j + 1) v h := fun h _ ↦ by
    simp only [Fintype.card_fin, D.upperChainDetShift_sub_eq_columnCount j v, Int.toNat_natCast]
    split_ifs with h1 h2
    · exact (D.upperChainColumnCount_succ_of_lt j v h1).symm
    · rw [h2]
    · exact (D.upperChainColumnCount_succ_eq_zero_of_gt j v
        (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))).symm
  exact ⟨fun h ↦ h.congr hκ, fun h ↦ h.congr fun i hi ↦ (hκ i hi).symm⟩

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
    φ ∈ D.upperChainLevelForms j ↔ ∀ (u : D.upperChainLevel j) (g), φ.val (g * u) = φ.val g :=
  FramedHermitianSpace.mem_algebraicModularFormsOfLevel_one_iff_of_isOpen
    (FramedHermitianSpace.standard E (Fin (D.upperChainRank j)))
    (D.upperChainWeightRep j) (D.isUnitaryLevel_upperChainLevel j).isOpen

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
          BoundedSSYT (D.upperChainRank j) (D.upperChainWeightDiagram j v)) :=
  FramedHermitianSpace.finrank_algebraicModularFormsOfLevel_schurWeightRep
    (FramedHermitianSpace.standard E (Fin (D.upperChainRank j)))
    (P.hostCMType s) (D.upperChainWeightDiagram j) (D.upperChainDetShift j)
    (D.isUnitaryLevel_upperChainLevel j).isOpen (D.mackeySubgroup_upperChainLevel_eq_bot j)

end TauCeti.OneSidedBound.AdmissibleData
