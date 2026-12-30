/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DivisibilityNormalization
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Collision.Basic
public import TauCeti.NumberTheory.ThetaLift.Direction.PredictedDivisibility.Basic
public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.BoxCount
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.PositiveJetGain
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CongruenceError
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget
import TauCeti.NumberTheory.ThetaLift.LiftDiagram.BoxCount

/-!
# The divisibility bound of one lift on admissible data

For admissible data `D`, a prime `p`, a lift step `j < 2 ^ D.e`, and a set `S` of cyclotomic
places, the lift diagram at step `j` has columns of height `1` (the `x * b` long-row columns at
each `a`-place) together with ordinary column blocks of heights `k, k + (5r + 1), …, k + j(5r + 1)`
below the target rank `n_{j+1} = k + (j + 1)(5r + 1)`. Erasing the height-one columns at the places
in `S` leaves a diagram whose predicted divisibility (`TauCeti.predictedDivisibility`) plus
`γ_p` per erased box, less the logarithmic congruence error `f n_{j+1}³ (1 + log_p max(B, 1))`,
is the divisibility bound `D.divisibilityBound p j S`.

At every small nonsplit prime `p < x₁`, this bound is at least one lift's share `gain(p) / m`
of the prime gain, minus the collision sum `coll_p(S)`, plus the surplus
`v(π_p) · #(Φ_a ∩ S) · a / x₁` from the erased `a`-places, minus the per-lift loss
`f (log b)² a / (m p)`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.liftBlockHeight`: the heights of the ordinary column blocks
  at step `j`, indexed by `Fin (j + 1)`.
* `TauCeti.OneSidedBound.AdmissibleData.liftBlockCount`: the column multiplicities of the lift
  diagram at step `j` in the `Option (Fin (j + 1))` block format of `predictedDivisibility`.
* `TauCeti.OneSidedBound.AdmissibleData.lowColumns`: the number of ordinary (non-height-one)
  columns at a place at step `j`.
* `TauCeti.OneSidedBound.AdmissibleData.lowBoxes`: the number of boxes in the ordinary columns at
  a place at step `j`.
* `TauCeti.OneSidedBound.AdmissibleData.divisibilityBound`: the divisibility bound `D_p(j, S)` of
  lift step `j` at prime `p` with height-one columns erased at `S`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.directionBoxCount_liftBlockCount_eq_card_liftDiagram`: the
  block box count equals the cardinality of `ThetaLift.liftDiagram`.
* `TauCeti.OneSidedBound.AdmissibleData.gammaPrime_mul_lowColumns_le`: `γ_p · lc_j(τ) ≤ a / (p m)`.
* `TauCeti.OneSidedBound.AdmissibleData.le_divisibilityBound`: at a small nonsplit prime `p` and
  step `j < 2 ^ D.e`, only collisions lose from `gain(p) / m`.

## Provenance

Adapted from `New.Data.lowColumns`, `New.Data.lowBoxes`, `New.Data.divisibilityBound`,
`New.Data.gammaPrime_mul_lowColumns_le`, and `New.Data.le_divisibilityBound` in
`grh/src/New/UpperBound/Divisibility/JetExponent.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public noncomputable section

open Finset Real TauCeti.ComplexMultiplication
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-! ### Column blocks of the lift diagrams -/

/-- The heights of the ordinary column blocks at step `j`, indexed by `i : Fin (j + 1)`:
`k + i * (5r + 1)` with `k = 3 ^ e' + 1 - 2 ^ e` and `r = 3 ^ e'`. -/
def liftBlockHeight (j : ℕ) (i : Fin (j + 1)) : ℕ :=
  (3 ^ D.e' + 1 - 2 ^ D.e) + i.val * (5 * 3 ^ D.e' + 1)

/-- Unfold the ordinary block height at step `j`. -/
theorem liftBlockHeight_def (j : ℕ) (i : Fin (j + 1)) :
    D.liftBlockHeight j i = (3 ^ D.e' + 1 - 2 ^ D.e) + i.val * (5 * 3 ^ D.e' + 1) := (rfl)

/-- The initial ordinary block has height `k = 3 ^ e' + 1 - 2 ^ e`. -/
@[simp] theorem liftBlockHeight_zero (j : ℕ) :
    D.liftBlockHeight j 0 = 3 ^ D.e' + 1 - 2 ^ D.e := by
  simp [liftBlockHeight_def]

/-- The column multiplicities of the lift diagram at step `j` and place `τ`, in the
`Option (Fin (j + 1))` block format of `TauCeti.predictedDivisibility`:
`none` holds the `x * b` height-one columns at `a`-places, `some 0` holds the height-`k` block,
and `some (u + 1)` holds the block of height `k + (u + 1) * (5r + 1)`. -/
def liftBlockCount (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : Option (Fin (j + 1)) → ℕ
  | none => if τ ∈ D.aPlaces then x * D.b else 0
  | some i =>
      if i.val = 0 then
        D.cutoffWeight τ + 3 * (3 ^ D.e') ^ 8 -
          ((3 ^ D.e' + 1 - 2 ^ D.e) + (5 * 3 ^ D.e' + 1)) / 2
      else 2 * (3 ^ D.e') ^ 8 - (5 * 3 ^ D.e' + 1)

/-- The height-one column count at `τ` is `x * b` at an `a`-place and `0` elsewhere. -/
@[simp] theorem liftBlockCount_none (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.liftBlockCount j τ none = if τ ∈ D.aPlaces then x * D.b else 0 := (rfl)

/-- The ordinary column count at block `i : Fin (j + 1)`. -/
@[simp] theorem liftBlockCount_some (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) (i : Fin (j + 1)) :
    D.liftBlockCount j τ (some i) =
      if i.val = 0 then
        D.cutoffWeight τ + 3 * (3 ^ D.e') ^ 8 -
          ((3 ^ D.e' + 1 - 2 ^ D.e) + (5 * 3 ^ D.e' + 1)) / 2
      else 2 * (3 ^ D.e') ^ 8 - (5 * 3 ^ D.e' + 1) := (rfl)

/-- The number of ordinary (non-height-one) columns at `τ` in the lift diagram at step `j`. -/
def lowColumns (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  ∑ i : Fin (j + 1), D.liftBlockCount j τ (some i)

/-- Unfold `lowColumns`. -/
theorem lowColumns_def (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.lowColumns j τ = ∑ i : Fin (j + 1), D.liftBlockCount j τ (some i) := (rfl)

/-- The number of boxes in the ordinary (non-height-one) columns at `τ` in the lift diagram at
step `j`. -/
def lowBoxes (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  ∑ i : Fin (j + 1), D.liftBlockCount j τ (some i) * D.liftBlockHeight j i

/-- Unfold `lowBoxes`. -/
theorem lowBoxes_def (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.lowBoxes j τ = ∑ i : Fin (j + 1), D.liftBlockCount j τ (some i) * D.liftBlockHeight j i :=
  (rfl)

/-- The divisibility bound `D_p(j, S)` of lift step `j` at prime `p` with height-one columns erased
at `S`: the predicted divisibility of the erased diagram, plus `γ_p` per erased box, less the
logarithmic congruence error `f n_{j+1}³ (1 + log_p max(B, 1))`. -/
def divisibilityBound (p j : ℕ) (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
  let next : ℕ → (ZMod (P.q₁ (22 * D.e)))ˣ → (ZMod (P.q₁ (22 * D.e)))ˣ :=
    fun e τ ↦ P.placeOfInt (22 * D.e) (-((p : ℤ) ^ e)) * τ
  let a := D.liftBlockCount j
  let aS := eraseMarkedColumns (fun τ ↦ decide (τ ∈ S)) a
  let B := ∑ τ, directionBoxCount (D.liftBlockHeight j) (a τ)
  let BS := ∑ τ, directionBoxCount (D.liftBlockHeight j) (aS τ)
  let n := (3 ^ D.e' + 1 - 2 ^ D.e) + (j + 1) * (5 * 3 ^ D.e' + 1)
  predictedDivisibility P.d p (D.liftBlockHeight j) aS next +
    gammaPrime P.d p * ((B : ℝ) - (BS : ℝ)) -
    (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (n : ℝ) ^ 3 *
      (1 + logb p (max (B : ℝ) 1))

/-- Unfold `divisibilityBound`. -/
theorem divisibilityBound_def (p j : ℕ) (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.divisibilityBound p j S =
      let next : ℕ → (ZMod (P.q₁ (22 * D.e)))ˣ → (ZMod (P.q₁ (22 * D.e)))ˣ :=
        fun e τ ↦ P.placeOfInt (22 * D.e) (-((p : ℤ) ^ e)) * τ
      let a := D.liftBlockCount j
      let aS := eraseMarkedColumns (fun τ ↦ decide (τ ∈ S)) a
      let B := ∑ τ, directionBoxCount (D.liftBlockHeight j) (a τ)
      let BS := ∑ τ, directionBoxCount (D.liftBlockHeight j) (aS τ)
      let n := (3 ^ D.e' + 1 - 2 ^ D.e) + (j + 1) * (5 * 3 ^ D.e' + 1)
      predictedDivisibility P.d p (D.liftBlockHeight j) aS next +
        gammaPrime P.d p * ((B : ℝ) - (BS : ℝ)) -
        (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (n : ℝ) ^ 3 *
          (1 + logb p (max (B : ℝ) 1)) := (rfl)

/-! ### Box counts and ordinary-column bounds -/

/-- The block box count at `τ` equals the cardinality of `ThetaLift.liftDiagram`. -/
theorem directionBoxCount_liftBlockCount_eq_card_liftDiagram (j : ℕ)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    directionBoxCount (D.liftBlockHeight j) (D.liftBlockCount j τ) =
      (ThetaLift.liftDiagram (3 ^ D.e' + 1 - 2 ^ D.e) (5 * 3 ^ D.e' + 1) j
        (if τ ∈ D.aPlaces then x * D.b else 0) (D.cutoffWeight τ) ((3 ^ D.e') ^ 8)).card := by
  set k := 3 ^ D.e' + 1 - 2 ^ D.e
  set step := 5 * 3 ^ D.e' + 1
  set g := (3 ^ D.e') ^ 8
  set aτ := if τ ∈ D.aPlaces then x * D.b else 0
  have hk_pos : 0 < k := D.three_pow_add_one_sub_two_pow_pos
  rw [YoungDiagram.card_eq_sum_range_rowLen _ (ThetaLift.colLen_zero_liftDiagram_le ..)]
  have hrow : ∑ r ∈ range (k + j * step),
      (ThetaLift.liftDiagram k step j aτ (D.cutoffWeight τ) g).rowLen r =
      ∑ r : Fin (k + j * step),
        ((if (r : ℕ) = 0 then aτ else 0) +
          (if (r : ℕ) < k then D.cutoffWeight τ + 3 * g - (k + step) / 2 else 0) +
          ∑ u ∈ range j, if (r : ℕ) < k + (u + 1) * step then 2 * g - step else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun r _ ↦ ThetaLift.rowLen_liftDiagram k step j aτ (D.cutoffWeight τ) g r
  rw [hrow, sum_add_distrib, sum_add_distrib]
  have h1 : (∑ r : Fin (k + j * step), if (r : ℕ) = 0 then aτ else 0) = aτ := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r = 0 then aτ else 0)]
    simp [Nat.add_pos_left hk_pos (j * step)]
  have h2 : (∑ r : Fin (k + j * step),
      if (r : ℕ) < k then D.cutoffWeight τ + 3 * g - (k + step) / 2 else 0) =
      (D.cutoffWeight τ + 3 * g - (k + step) / 2) * k := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦
      if r < k then D.cutoffWeight τ + 3 * g - (k + step) / 2 else 0),
      sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
    have hfilt : (range (k + j * step)).filter (· < k) = range k := by
      ext r; simp only [mem_filter, mem_range]; omega
    rw [hfilt, card_range]
  have h3 : (∑ r : Fin (k + j * step),
      ∑ u ∈ range j, if (r : ℕ) < k + (u + 1) * step then 2 * g - step else 0) =
      ∑ u ∈ range j, (2 * g - step) * (k + (u + 1) * step) := by
    rw [sum_comm]
    refine sum_congr rfl fun u hu ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun r ↦
      if r < k + (u + 1) * step then 2 * g - step else 0),
      sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
    have hle : k + (u + 1) * step ≤ k + j * step :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (mem_range.mp hu))) k
    have hfilt : (range (k + j * step)).filter (· < k + (u + 1) * step) =
        range (k + (u + 1) * step) := by
      ext r; simp only [mem_filter, mem_range]; omega
    rw [hfilt, card_range]
  rw [h1, h2, h3, directionBoxCount_def, Fin.sum_univ_succ]
  simp only [liftBlockCount_none, liftBlockCount_some, Fin.val_zero, ite_true,
    Fin.val_succ, Nat.succ_ne_zero, ite_false, liftBlockHeight_def, zero_mul, add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun u ↦
    (2 * g - step) * (k + (u + 1) * step)), add_assoc]

/-- Erasing the height-one columns at `S` removes `x * b` boxes at each `a`-place in `S`. -/
theorem sum_directionBoxCount_sub_eraseMarkedColumns (j : ℕ)
    (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    ((∑ τ, directionBoxCount (D.liftBlockHeight j) (D.liftBlockCount j τ) : ℕ) : ℝ) -
        ((∑ τ, directionBoxCount (D.liftBlockHeight j)
          (eraseMarkedColumns (fun τ ↦ decide (τ ∈ S)) (D.liftBlockCount j) τ) : ℕ) : ℝ) =
      ((D.aPlaces ∩ S).card : ℝ) * ((x * D.b : ℕ) : ℝ) := by
  have hdiff (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
      (directionBoxCount (D.liftBlockHeight j) (D.liftBlockCount j τ) : ℝ) -
        (directionBoxCount (D.liftBlockHeight j)
          (eraseMarkedColumns (fun τ ↦ decide (τ ∈ S)) (D.liftBlockCount j) τ) : ℝ) =
        if τ ∈ D.aPlaces ∩ S then ((x * D.b : ℕ) : ℝ) else 0 := by
    rw [directionBoxCount_eraseMarkedColumns, directionBoxCount_def]
    push_cast
    by_cases hA : τ ∈ D.aPlaces <;> by_cases hS : τ ∈ S <;> simp [hA, hS]
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  simp_rw [hdiff, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

/-- The half-gap slack `(2j + 3) * (3 ^ e') ^ 8 * n_j` fits inside `x ^ 60` for `j ≤ 2 ^ e`. -/
private theorem slack_mul_rank_le_pow_sixty {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    (2 * j + 3) * ((3 ^ D.e') ^ 8) *
      ((3 ^ D.e' + 1 - 2 ^ D.e) + j * (5 * 3 ^ D.e' + 1)) ≤ x ^ 60 := by
  have hx : 20 ≤ x := (by decide : 20 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
  have hx₂ : 3 ≤ x ^ 2 := (by omega : 3 ≤ x).trans (Nat.le_self_pow (by decide) x)
  have hm : 2 ^ D.e ≤ x := D.chainLength_le_cutoff
  have hc : 2 * j + 3 ≤ x ^ 3 := calc
    2 * j + 3 ≤ 3 * x := by omega
    _ ≤ x ^ 2 * x := Nat.mul_le_mul_right _ hx₂
    _ = x ^ 3 := by ring
  have hn : (3 ^ D.e' + 1 - 2 ^ D.e) + j * (5 * 3 ^ D.e' + 1) ≤ x ^ 7 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _).trans
      (definiteRank_le_pow_seven hx hm D.rank_mem.2)
  have hg : (3 ^ D.e') ^ 8 ≤ x ^ 41 := calc
    (3 ^ D.e') ^ 8 ≤ (3 * x ^ 5) ^ 8 := Nat.pow_le_pow_left D.rank_mem.2 8
    _ = 3 ^ 8 * x ^ 40 := by ring
    _ ≤ x * x ^ 40 := Nat.mul_le_mul_right _ D.three_pow_eight_le_cutoff
    _ = x ^ 41 := by ring
  calc (2 * j + 3) * ((3 ^ D.e') ^ 8) *
        ((3 ^ D.e' + 1 - 2 ^ D.e) + j * (5 * 3 ^ D.e' + 1))
      ≤ x ^ 3 * x ^ 41 * x ^ 7 := Nat.mul_le_mul (Nat.mul_le_mul hc hg) hn
    _ = x ^ 51 := by ring
    _ ≤ x ^ 60 := Nat.pow_le_pow_right D.x_pos (by decide)

/-- The number of ordinary columns at `τ` at step `j ≤ 2 ^ e` is at most
`D.cutoffWeight τ + x ^ 60`. -/
theorem lowColumns_le {j : ℕ} (hj : j ≤ 2 ^ D.e) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.lowColumns j τ ≤ D.cutoffWeight τ + x ^ 60 := by
  set k := 3 ^ D.e' + 1 - 2 ^ D.e
  set step := 5 * 3 ^ D.e' + 1
  set g := (3 ^ D.e') ^ 8
  have hn_pos : 1 ≤ k + j * step :=
    D.three_pow_add_one_sub_two_pow_pos.trans_le (Nat.le_add_right _ _)
  have hslack : (2 * j + 3) * g ≤ x ^ 60 :=
    (Nat.le_mul_of_pos_right _ hn_pos).trans (D.slack_mul_rank_le_pow_sixty hj)
  rw [lowColumns_def, Fin.sum_univ_succ]
  simp only [liftBlockCount_some, Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero,
    ite_false, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : D.cutoffWeight τ + 3 * g - (k + step) / 2 ≤ D.cutoffWeight τ + 3 * g := Nat.sub_le _ _
  have h2 : j * (2 * g - step) ≤ j * (2 * g) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  linarith

/-- The ordinary boxes at `τ` are at least `k * D.cutoffWeight τ`, coming from the height-`k`
block alone. -/
theorem mul_cutoffWeight_le_lowBoxes (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (3 ^ D.e' + 1 - 2 ^ D.e) * D.cutoffWeight τ ≤ D.lowBoxes j τ := by
  set k := 3 ^ D.e' + 1 - 2 ^ D.e
  set step := 5 * 3 ^ D.e' + 1
  set g := (3 ^ D.e') ^ 8
  have hr2 : 2 ≤ 3 ^ D.e' := (by decide : 2 ≤ 3).trans (Nat.le_self_pow D.e'_pos.ne' 3)
  have hhalf : (k + step) / 2 ≤ 3 * g := by
    have := sourceRank_add_rowStep_add_one_le_halfGap (m := 2 ^ D.e) hr2
    omega
  rw [lowBoxes_def, Fin.sum_univ_succ]
  simp only [liftBlockCount_some, Fin.val_zero, ite_true, liftBlockHeight_zero]
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [mul_comm k]
  exact Nat.mul_le_mul_right k (by omega)

/-- The ordinary boxes at `τ` at step `j ≤ 2 ^ e` are at most
`k * D.cutoffWeight τ + x ^ 60`. -/
theorem lowBoxes_le {j : ℕ} (hj : j ≤ 2 ^ D.e) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.lowBoxes j τ ≤ (3 ^ D.e' + 1 - 2 ^ D.e) * D.cutoffWeight τ + x ^ 60 := by
  set k := 3 ^ D.e' + 1 - 2 ^ D.e
  set step := 5 * 3 ^ D.e' + 1
  set g := (3 ^ D.e') ^ 8
  have hslack : (2 * j + 3) * g * (k + j * step) ≤ x ^ 60 := D.slack_mul_rank_le_pow_sixty hj
  rw [lowBoxes_def, Fin.sum_univ_succ]
  simp only [liftBlockCount_some, Fin.val_zero, ite_true,
    Fin.val_succ, Nat.succ_ne_zero, ite_false, liftBlockHeight_def, zero_mul, add_zero]
  have h0 : (D.cutoffWeight τ + 3 * g - (k + step) / 2) * k ≤
      k * D.cutoffWeight τ + 3 * g * (k + j * step) := by
    calc (D.cutoffWeight τ + 3 * g - (k + step) / 2) * k
        ≤ (D.cutoffWeight τ + 3 * g) * k := Nat.mul_le_mul_right k (Nat.sub_le _ _)
      _ = k * D.cutoffWeight τ + 3 * g * k := by ring
      _ ≤ k * D.cutoffWeight τ + 3 * g * (k + j * step) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
  have htail : ∑ i : Fin j, (2 * g - step) * (k + (i.val + 1) * step) ≤
      j * (2 * g * (k + j * step)) := by
    calc ∑ i : Fin j, (2 * g - step) * (k + (i.val + 1) * step)
        ≤ ∑ _i : Fin j, (2 * g) * (k + j * step) := sum_le_sum fun i _ ↦
          Nat.mul_le_mul (Nat.sub_le _ _)
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)) k)
      _ = j * (2 * g * (k + j * step)) := by simp
  calc (D.cutoffWeight τ + 3 * g - (k + step) / 2) * k +
        ∑ i : Fin j, (2 * g - step) * (k + (i.val + 1) * step)
      ≤ k * D.cutoffWeight τ + 3 * g * (k + j * step) + j * (2 * g * (k + j * step)) :=
        Nat.add_le_add h0 htail
    _ = k * D.cutoffWeight τ + (2 * j + 3) * g * (k + j * step) := by ring
    _ ≤ k * D.cutoffWeight τ + x ^ 60 := Nat.add_le_add_left hslack _

/-- `4 * 2 ^ D.e ≤ x`. -/
private theorem four_mul_chainLength_le_x : 4 * 2 ^ D.e ≤ x := by
  have hx64 : 64 ≤ x := (by decide : 64 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
  calc (4 * 2 ^ D.e) ^ 2 = 16 * (2 ^ D.e) ^ 2 := by ring
    _ ≤ 16 * (4 * x) := Nat.mul_le_mul_left 16 D.chainLength_sq_mem.2
    _ = 64 * x := by ring
    _ ≤ x * x := Nat.mul_le_mul_right x hx64
    _ = x ^ 2 := by ring

/-- `γ_p · lc_j(τ) ≤ a / (p · m)` for every `p`, step `j ≤ 2 ^ e`, and place `τ`. -/
theorem gammaPrime_mul_lowColumns_le (p : ℕ) {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    gammaPrime P.d p * (D.lowColumns j τ : ℝ) ≤
      ((x * D.b : ℕ) : ℝ) / (p : ℝ) / (2 ^ D.e : ℕ) := by
  by_cases hp2 : 2 ≤ p
  · have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hp0 : (0 : ℝ) < p := by linarith
    have hm0 : (0 : ℝ) < (2 ^ D.e : ℕ) := by positivity
    have hinv : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hp0]
      linarith
    have hlow : (D.lowColumns j τ : ℝ) ≤ 2 * (D.b : ℝ) := by
      have h1 : D.lowColumns j τ ≤ D.b + D.b :=
        (D.lowColumns_le hj τ).trans (Nat.add_le_add (D.cutoffWeight_mem_Icc τ).2
          (D.pow_x_le_b (by decide)))
      exact_mod_cast h1.trans_eq (by ring)
    have h4m : 4 * ((2 ^ D.e : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast D.four_mul_chainLength_le_x
    calc gammaPrime P.d p * (D.lowColumns j τ : ℝ)
        ≤ (1 / ((p : ℝ) - 1)) * (2 * (D.b : ℝ)) :=
          mul_le_mul (gammaPrime_le_one_div (by omega)) hlow (Nat.cast_nonneg _)
            (div_nonneg zero_le_one (by linarith))
      _ ≤ (2 / (p : ℝ)) * (2 * (D.b : ℝ)) := by gcongr
      _ = 4 * (D.b : ℝ) / (p : ℝ) := by ring
      _ ≤ ((x * D.b : ℕ) : ℝ) / (p : ℝ) / (2 ^ D.e : ℕ) := by
          rw [Nat.cast_mul, le_div_iff₀ hm0, div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hp0.le
          nlinarith [Nat.cast_nonneg (α := ℝ) D.b]
  · have hp1 : p = 0 ∨ p = 1 := by omega
    rcases hp1 with rfl | rfl
    · have h0 : gammaPrime P.d 0 = 0 := by
        rw [gammaPrime_of_ne_of_legendreSym_ne_neg_one P.prime_d.ne_zero.symm]
        simp
      rw [h0, zero_mul]
      positivity
    · have h1 : gammaPrime P.d 1 = 0 := by
        rw [gammaPrime_of_ne_of_legendreSym_ne_neg_one P.prime_d.one_lt.ne]
        simp
      rw [h1, zero_mul]
      positivity

/-! ### The ramified deduction at `e = 0` -/

/-- `2 * P.d * 2 ^ D.e ≤ x`. -/
private theorem two_mul_d_mul_chainLength_le_x : 2 * P.d * 2 ^ D.e ≤ x := by
  have hd : (P.d : ℝ) ≤ log (D.b : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans D.max_le_log_b)
  have hlog : 1 ≤ log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
  have hd4 : (P.d : ℝ) ^ 4 ≤ (x : ℝ) := calc
    (P.d : ℝ) ^ 4 ≤ log (D.b : ℝ) ^ 4 := by gcongr
    _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ hlog (by decide)
    _ ≤ (x : ℝ) := D.log_b_pow_le
  have hd4N : P.d ^ 4 ≤ x := by exact_mod_cast hd4
  have hx256 : 256 ≤ x := (by decide : 256 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Nat.zero_le _)
  calc (2 * P.d * 2 ^ D.e) ^ 4 = 16 * P.d ^ 4 * ((2 ^ D.e) ^ 2) ^ 2 := by ring
    _ ≤ 16 * x * (4 * x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 hd4N) (Nat.pow_le_pow_left D.chainLength_sq_mem.2 2)
    _ = 256 * x ^ 3 := by ring
    _ ≤ x * x ^ 3 := Nat.mul_le_mul_right _ hx256
    _ = x ^ 4 := by ring

/-- At a non-`b`-place `σ`, `lowBoxes j σ ≤ a / d / m`. -/
private theorem lowBoxes_le_div_d_div_chainLength {j : ℕ} (hj : j ≤ 2 ^ D.e)
    {σ : (ZMod (P.q₁ (22 * D.e)))ˣ} (hσ : σ ∉ D.bPlaces) :
    (D.lowBoxes j σ : ℝ) ≤ ((x * D.b : ℕ) : ℝ) / P.d / (2 ^ D.e : ℕ) := by
  have hd_pos : (0 : ℝ) < P.d := Nat.cast_pos.mpr P.prime_d.pos
  have hm_pos : (0 : ℝ) < (2 ^ D.e : ℕ) := by positivity
  have hk : 3 ^ D.e' + 1 - 2 ^ D.e ≤ x ^ 6 :=
    (sourceRank_mem_Icc ((by decide : 4 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff)
      D.chainLength_le_cutoff D.rank_mem.1 D.rank_mem.2).2
  have hcw : D.cutoffWeight σ = x * D.b / D.x₁ := by simp [cutoffWeight_def, hσ]
  have hlb : (D.lowBoxes j σ : ℝ) ≤ (x : ℝ) ^ 6 * (((x * D.b : ℕ) : ℝ) / D.x₁) + (x : ℝ) ^ 60 := by
    have h := D.lowBoxes_le hj σ
    rw [hcw] at h
    have hdiv : ((x * D.b / D.x₁ : ℕ) : ℝ) = ((x * D.b : ℕ) : ℝ) / D.x₁ :=
      Nat.cast_div_charZero D.x₁_dvd_mul_b
    calc (D.lowBoxes j σ : ℝ)
        ≤ ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * ((x * D.b / D.x₁ : ℕ) : ℝ) + (x : ℝ) ^ 60 := by
          exact_mod_cast h
      _ ≤ (x : ℝ) ^ 6 * (((x * D.b : ℕ) : ℝ) / D.x₁) + (x : ℝ) ^ 60 := by
          rw [hdiv]; gcongr; exact_mod_cast hk
  have hx60 : (x : ℝ) ^ 60 ≤ (x : ℝ) ^ 6 * (((x * D.b : ℕ) : ℝ) / D.x₁) := by
    have h1 : x ^ 60 * D.x₁ ≤ x * D.b := calc
      x ^ 60 * D.x₁ ≤ D.x₁ * D.x₁ := Nat.mul_le_mul_right _ (D.pow_x_le_x₁_of_le (by decide))
      _ = D.x₁ ^ 2 := by ring
      _ ≤ D.b := D.pow_x₁_le_b_of_le (by decide)
      _ ≤ x * D.b := Nat.le_mul_of_pos_left _ D.x_pos
    have h2 : (x : ℝ) ^ 60 ≤ ((x * D.b : ℕ) : ℝ) / D.x₁ :=
      (le_div_iff₀ (Nat.cast_pos.mpr D.x₁_pos)).mpr (by exact_mod_cast h1)
    have hx6 : (1 : ℝ) ≤ (x : ℝ) ^ 6 := by exact_mod_cast Nat.one_le_pow 6 x D.x_pos
    nlinarith
  have hcoeff : 2 * (x : ℝ) ^ 6 * P.d * (2 ^ D.e : ℕ) ≤ D.x₁ := by
    have h3 : x ^ 6 * (2 * P.d * 2 ^ D.e) ≤ D.x₁ := calc
      x ^ 6 * (2 * P.d * 2 ^ D.e) ≤ x ^ 6 * x :=
        Nat.mul_le_mul_left _ D.two_mul_d_mul_chainLength_le_x
      _ = x ^ 7 := by ring
      _ ≤ D.x₁ := D.pow_x_le_x₁_of_le (by decide)
    exact_mod_cast (show 2 * x ^ 6 * P.d * 2 ^ D.e ≤ D.x₁ by linarith)
  rw [le_div_iff₀ hm_pos, le_div_iff₀ hd_pos]
  have hmul : (D.lowBoxes j σ : ℝ) ≤ 2 * (x : ℝ) ^ 6 * (((x * D.b : ℕ) : ℝ) / D.x₁) := by linarith
  calc (D.lowBoxes j σ : ℝ) * (2 ^ D.e : ℕ) * (P.d : ℝ)
      ≤ (2 * (x : ℝ) ^ 6 * (((x * D.b : ℕ) : ℝ) / D.x₁)) * (2 ^ D.e : ℕ) * (P.d : ℝ) := by gcongr
    _ = (2 * (x : ℝ) ^ 6 * P.d * (2 ^ D.e : ℕ)) / D.x₁ * ((x * D.b : ℕ) : ℝ) := by ring
    _ ≤ 1 * ((x * D.b : ℕ) : ℝ) := by
        gcongr; exact (div_le_one (Nat.cast_pos.mpr D.x₁_pos)).mpr hcoeff
    _ = ((x * D.b : ℕ) : ℝ) := one_mul _

/-- In `(ZMod P.q₀)ˣ`, `-1 ≠ 1`, so multiplication by `-1` changes the class modulo `q₀`. -/
private theorem neg_one_ne_one_zmod_q₀ (P : Parameters) : (-1 : (ZMod P.q₀)ˣ) ≠ 1 := by
  intro h
  have hval : (-1 : ZMod P.q₀) = 1 := by simpa using congrArg Units.val h
  have h2 : (2 : ZMod P.q₀) = 0 := by
    have : (1 : ZMod P.q₀) + 1 = 0 := by
      calc (1 : ZMod P.q₀) + 1 = -1 + 1 := by rw [hval]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using this
  have hdvd : P.q₀ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P.q₀).mp (by simpa using h2)
  have hq₀ : 1680 ≤ P.q₀ := Nat.le_of_dvd P.q₀_pos P.dvd_q₀
  have hq₀_le : P.q₀ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Per-place deduction cost at `p = d` and `e = 0` is at most `3 * (a / d / m)`. -/
private theorem directionDeductionCost_zero_le {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    let next0 := P.placeOfInt (22 * D.e) (-((P.d : ℤ) ^ 0)) * τ
    let aS := eraseMarkedColumns (fun σ ↦ decide (σ ∈ S)) (D.liftBlockCount j)
    (directionDeductionCost (D.liftBlockHeight j) (aS τ) (aS next0) (P.d ^ 0) false false : ℝ) ≤
      3 * (((x * D.b : ℕ) : ℝ) / P.d / (2 ^ D.e : ℕ)) := by
  intro next0 aS
  set u : ℝ := ((x * D.b : ℕ) : ℝ) / P.d / (2 ^ D.e : ℕ)
  have hu_nonneg : 0 ≤ u := by positivity
  have hcols (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : (D.lowColumns j σ : ℝ) ≤ u := by
    have hlow : (D.lowColumns j σ : ℝ) ≤ 2 * D.b := by
      exact_mod_cast (D.lowColumns_le hj σ).trans ((Nat.add_le_add (D.cutoffWeight_mem_Icc σ).2
        (D.pow_x_le_b (by decide))).trans_eq (by ring))
    have hdm : 2 * (P.d : ℝ) * (2 ^ D.e : ℕ) ≤ x := by
      exact_mod_cast D.two_mul_d_mul_chainLength_le_x
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ D.e : ℕ)),
      le_div_iff₀ (Nat.cast_pos.mpr P.prime_d.pos), Nat.cast_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) D.b]
  have hnext0 : ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) next0 =
      -ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ := Units.ext (by simp [next0])
  rw [pow_zero, directionDeductionCost_def]
  simp only [Bool.false_eq_true, ite_false, one_mul, Nat.cast_add, Nat.cast_min, Nat.cast_sum,
    Nat.cast_mul]
  have hA_disj : τ ∉ D.aPlaces ∨ next0 ∉ D.aPlaces := by
    by_contra h; push Not at h
    have h2 := D.mem_aPlaces.mp h.2; rw [hnext0, D.mem_aPlaces.mp h.1] at h2
    exact neg_one_ne_one_zmod_q₀ P h2
  have hB_disj : τ ∉ D.bPlaces ∨ next0 ∉ D.bPlaces := by
    by_contra h; push Not at h
    have h2 := D.bPlaces_class next0 h.2; rw [hnext0, D.bPlaces_class τ h.1, neg_neg] at h2
    exact neg_one_ne_one_zmod_q₀ P h2.symm
  have hmin1 : min (aS τ none : ℝ)
      ((∑ i : Fin (j + 1), (aS next0 (some i) : ℝ)) + (aS next0 none : ℝ)) ≤ u := by
    rcases hA_disj with hτ | hσ
    · exact min_le_of_left_le (by simp [aS, hτ, hu_nonneg])
    · refine min_le_of_right_le ?_
      have hzero : aS next0 none = 0 := by simp [aS, hσ]
      rw [hzero, Nat.cast_zero, add_zero]
      have h := hcols next0; rw [lowColumns_def, Nat.cast_sum] at h
      simpa only [aS, eraseMarkedColumns_some] using h
  have hmin2 : min (∑ i : Fin (j + 1), (aS τ (some i) : ℝ) * (D.liftBlockHeight j i : ℝ))
      (∑ i : Fin (j + 1), (aS next0 (some i) : ℝ) * (D.liftBlockHeight j i : ℝ)) ≤ u := by
    have hbox_eq (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
        (∑ i : Fin (j + 1), (aS σ (some i) : ℝ) * (D.liftBlockHeight j i : ℝ)) =
          (D.lowBoxes j σ : ℝ) := by
      rw [lowBoxes_def, Nat.cast_sum]
      exact sum_congr rfl fun _ _ ↦ by simp only [aS, eraseMarkedColumns_some, Nat.cast_mul]
    rw [hbox_eq τ, hbox_eq next0]
    rcases hB_disj with hτ | hσ
    · exact min_le_of_left_le (D.lowBoxes_le_div_d_div_chainLength hj hτ)
    · exact min_le_of_right_le (D.lowBoxes_le_div_d_div_chainLength hj hσ)
  have hmid : (∑ i : Fin (j + 1), (aS τ (some i) : ℝ)) ≤ u := by
    have h := hcols τ; rw [lowColumns_def, Nat.cast_sum] at h
    simpa only [aS, eraseMarkedColumns_some] using h
  linarith

/-- At `p = d` and `e = 0`, the deduction divided by `2` is at most `2 * f * (a / d / m)`. -/
private theorem directionDeduction_zero_div_two_le {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    let next : ℕ → (ZMod (P.q₁ (22 * D.e)))ˣ → (ZMod (P.q₁ (22 * D.e)))ˣ :=
      fun e τ ↦ P.placeOfInt (22 * D.e) (-((P.d : ℤ) ^ e)) * τ
    let aS := eraseMarkedColumns (fun τ ↦ decide (τ ∈ S)) (D.liftBlockCount j)
    directionDeduction P.d (D.liftBlockHeight j) aS next (fun _ ↦ false) 0 / 2 ≤
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
        (2 * (((x * D.b : ℕ) : ℝ) / P.d / (2 ^ D.e : ℕ))) := by
  intro next aS
  set u : ℝ := ((x * D.b : ℕ) : ℝ) / P.d / (2 ^ D.e : ℕ)
  rw [directionDeduction_def]
  have hsum : (∑ τ, (directionDeductionCost (D.liftBlockHeight j) (aS τ) (aS (next 0 τ))
      (P.d ^ 0) false false : ℝ) / ((P.d ^ 0 : ℕ) : ℝ)) ≤
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (3 * u) := by
    calc _ ≤ ∑ _τ : (ZMod (P.q₁ (22 * D.e)))ˣ, 3 * u := sum_le_sum fun τ _ ↦ by
          rw [pow_zero, Nat.cast_one, div_one]
          exact D.directionDeductionCost_zero_le hj S τ
      _ = _ := by simp
  have hfu : 0 ≤ (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * u := by positivity
  linarith

/-! ### The divisibility bound: only collisions lose -/

/-- The positive-part terms in `predictedDivisibility` are summable over `I_p`. -/
private theorem summable_predictedDivisibility_pos {p : ℕ} (hp : p.Prime) (j : ℕ)
    (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    let next : ℕ → (ZMod (P.q₁ (22 * D.e)))ˣ → (ZMod (P.q₁ (22 * D.e)))ˣ :=
      fun e τ ↦ P.placeOfInt (22 * D.e) (-((p : ℤ) ^ e)) * τ
    let aS := eraseMarkedColumns (fun τ ↦ decide (τ ∈ S)) (D.liftBlockCount j)
    Summable fun e : positivePartnerExponents P.d p ↦
      ∑ τ, ((((aS τ none : ℝ) / p ^ (e : ℕ) -
          ((∑ i, aS (next e τ) (some i) + aS (next e τ) none : ℕ) : ℝ))⁺ +
        (((∑ i, aS τ (some i) * D.liftBlockHeight j i : ℕ) : ℝ) / p ^ (e : ℕ) -
          ((∑ i, aS (next e τ) (some i) * D.liftBlockHeight j i : ℕ) : ℝ))⁺)) := by
  intro next aS
  have : Fact p.Prime := ⟨hp⟩
  refine (hasSum_div_pow_positivePartnerExponents (d := P.d) (p := p)
    (∑ τ, ((aS τ none : ℝ) + (D.lowBoxes j τ : ℝ)))).summable.of_norm_bounded fun e ↦ ?_
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ add_nonneg (posPart_nonneg _) (posPart_nonneg _)),
    sum_div]
  refine sum_le_sum fun τ _ ↦ ?_
  rw [add_div]
  refine add_le_add ?_ ?_
  · rw [posPart_def]
    exact max_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
  · have hbox : ((∑ i, aS τ (some i) * D.liftBlockHeight j i : ℕ) : ℝ) = D.lowBoxes j τ := by
      simp only [aS, eraseMarkedColumns_some, lowBoxes_def]
    rw [hbox, posPart_def]
    exact max_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)

/-- The finite sum over `E` of the positive-part terms is at most the `tsum` over `I_p`. -/
private theorem sum_E_le_tsum_predictedDivisibility_pos {p : ℕ} (hp : p.Prime) (j : ℕ)
    (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    let E := (Ioo 0 (Nat.clog p D.x₁)).filter
      (fun e ↦ p = P.d ∨ legendreSym P.d p = -1 ∧ Odd e)
    let next : ℕ → (ZMod (P.q₁ (22 * D.e)))ˣ → (ZMod (P.q₁ (22 * D.e)))ˣ :=
      fun e τ ↦ P.placeOfInt (22 * D.e) (-((p : ℤ) ^ e)) * τ
    let L (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
      if σ ∈ D.aPlaces \ S then ((x * D.b : ℕ) : ℝ) else 0
    let aS := eraseMarkedColumns (fun τ ↦ decide (τ ∈ S)) (D.liftBlockCount j)
    (∑ e ∈ E, ∑ τ,
        (max (L τ / ((p ^ e : ℕ) : ℝ) - L (next e τ) - (D.lowColumns j (next e τ) : ℝ)) 0 +
          max ((D.lowBoxes j τ : ℝ) / ((p ^ e : ℕ) : ℝ) - (D.lowBoxes j (next e τ) : ℝ)) 0)) ≤
      ∑' e : positivePartnerExponents P.d p,
        ∑ τ, ((((aS τ none : ℝ) / p ^ (e : ℕ) -
            ((∑ i, aS (next e τ) (some i) + aS (next e τ) none : ℕ) : ℝ))⁺ +
          (((∑ i, aS τ (some i) * D.liftBlockHeight j i : ℕ) : ℝ) / p ^ (e : ℕ) -
            ((∑ i, aS (next e τ) (some i) * D.liftBlockHeight j i : ℕ) : ℝ))⁺)) := by
  intro E next L aS
  have hE_sub : ∀ e ∈ E, e ∈ positivePartnerExponents P.d p := fun e he ↦ by
    have he' := mem_filter.mp he
    rw [mem_positivePartnerExponents_iff, mem_partnerExponents_iff]
    exact ⟨he'.2, (mem_Ioo.mp he'.1).1⟩
  have hterm_eq (e : positivePartnerExponents P.d p) :
      (∑ τ, ((((aS τ none : ℝ) / p ^ (e : ℕ) -
          ((∑ i, aS (next e τ) (some i) + aS (next e τ) none : ℕ) : ℝ))⁺ +
        (((∑ i, aS τ (some i) * D.liftBlockHeight j i : ℕ) : ℝ) / p ^ (e : ℕ) -
          ((∑ i, aS (next e τ) (some i) * D.liftBlockHeight j i : ℕ) : ℝ))⁺))) =
      ∑ τ, (max (L τ / ((p ^ (e : ℕ) : ℕ) : ℝ) - L (next e τ) -
          (D.lowColumns j (next e τ) : ℝ)) 0 +
        max ((D.lowBoxes j τ : ℝ) / ((p ^ (e : ℕ) : ℕ) : ℝ) -
          (D.lowBoxes j (next e τ) : ℝ)) 0) := by
    refine sum_congr rfl fun τ _ ↦ ?_
    have ha (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : (aS σ none : ℝ) = L σ := by
      by_cases hA : σ ∈ D.aPlaces <;> by_cases hS : σ ∈ S <;> simp [aS, L, hA, hS, -mem_aPlaces]
    have hC (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
        ((∑ i, aS σ (some i) : ℕ) : ℝ) = D.lowColumns j σ :=
      congrArg Nat.cast (sum_congr rfl fun _ _ ↦ eraseMarkedColumns_some _ _ _ _)
    have hB (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
        ((∑ i, aS σ (some i) * D.liftBlockHeight j i : ℕ) : ℝ) = D.lowBoxes j σ :=
      congrArg Nat.cast (sum_congr rfl fun _ _ ↦ by simp only [aS, eraseMarkedColumns_some])
    simp only [posPart_def, Nat.cast_add, ha, hC, hB, Nat.cast_pow]
    congr 1; congr 1; ring
  let Esub : Finset (positivePartnerExponents P.d p) :=
    E.attach.map ⟨fun e ↦ ⟨e.val, hE_sub e.val e.property⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hsum_eq : (∑ e ∈ Esub, ∑ τ, ((((aS τ none : ℝ) / p ^ (e : ℕ) -
        ((∑ i, aS (next e τ) (some i) + aS (next e τ) none : ℕ) : ℝ))⁺ +
      (((∑ i, aS τ (some i) * D.liftBlockHeight j i : ℕ) : ℝ) / p ^ (e : ℕ) -
        ((∑ i, aS (next e τ) (some i) * D.liftBlockHeight j i : ℕ) : ℝ))⁺))) =
      ∑ e ∈ E, ∑ τ,
        (max (L τ / ((p ^ e : ℕ) : ℝ) - L (next e τ) - (D.lowColumns j (next e τ) : ℝ)) 0 +
          max ((D.lowBoxes j τ : ℝ) / ((p ^ e : ℕ) : ℝ) - (D.lowBoxes j (next e τ) : ℝ)) 0) := by
    dsimp only [Esub]; rw [sum_map, ← sum_attach E]
    exact sum_congr rfl fun e _ ↦ hterm_eq ⟨e.val, hE_sub e.val e.property⟩
  rw [← hsum_eq]
  exact (D.summable_predictedDivisibility_pos hp j S).sum_le_tsum Esub fun _ _ ↦
    sum_nonneg fun _ _ ↦ add_nonneg (posPart_nonneg _) (posPart_nonneg _)

/-- The positive-exponent part of `predictedDivisibility` for `aS` is at least the finite sum over
`E = (Ioo 0 (Nat.clog p D.x₁)).filter (fun e ↦ p = d ∨ legendreSym d p = -1 ∧ Odd e)` less
`γ_p * ∑ τ, lowColumns j τ` and the ramified `e = 0` allowance. -/
private theorem sum_E_sub_le_predictedDivisibility {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : j ≤ 2 ^ D.e) (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    let E := (Ioo 0 (Nat.clog p D.x₁)).filter
      (fun e ↦ p = P.d ∨ legendreSym P.d p = -1 ∧ Odd e)
    let next : ℕ → (ZMod (P.q₁ (22 * D.e)))ˣ → (ZMod (P.q₁ (22 * D.e)))ˣ :=
      fun e τ ↦ P.placeOfInt (22 * D.e) (-((p : ℤ) ^ e)) * τ
    let L (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
      if σ ∈ D.aPlaces \ S then ((x * D.b : ℕ) : ℝ) else 0
    let aS := eraseMarkedColumns (fun τ ↦ decide (τ ∈ S)) (D.liftBlockCount j)
    piPrimeValuation P.d p * (∑ e ∈ E, ∑ τ,
        (max (L τ / ((p ^ e : ℕ) : ℝ) - L (next e τ) - (D.lowColumns j (next e τ) : ℝ)) 0 +
          max ((D.lowBoxes j τ : ℝ) / ((p ^ e : ℕ) : ℝ) - (D.lowBoxes j (next e τ) : ℝ)) 0)) -
      gammaPrime P.d p * ∑ τ, (D.lowColumns j τ : ℝ) -
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
        (2 * (((x * D.b : ℕ) : ℝ) / p / (2 ^ D.e : ℕ))) ≤
      predictedDivisibility P.d p (D.liftBlockHeight j) aS next := by
  intro E next L aS
  have : Fact p.Prime := ⟨hp⟩
  set v := piPrimeValuation P.d p
  set fpos : positivePartnerExponents P.d p → ℝ := fun e ↦
    ∑ τ, ((((aS τ none : ℝ) / p ^ (e : ℕ) -
        ((∑ i, aS (next e τ) (some i) + aS (next e τ) none : ℕ) : ℝ))⁺ +
      (((∑ i, aS τ (some i) * D.liftBlockHeight j i : ℕ) : ℝ) / p ^ (e : ℕ) -
        ((∑ i, aS (next e τ) (some i) * D.liftBlockHeight j i : ℕ) : ℝ))⁺))
  set fneg : positivePartnerExponents P.d p → ℝ := fun e ↦
    ∑ τ, ((∑ i, aS τ (some i) : ℕ) : ℝ) / p ^ (e : ℕ)
  have hfneg_sum : HasSum fneg ((∑ τ, (D.lowColumns j τ : ℝ)) * (gammaPrime P.d p / v)) := by
    have haS_col (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : (∑ i, aS τ (some i)) = D.lowColumns j τ :=
      sum_congr rfl fun _ _ ↦ eraseMarkedColumns_some _ _ _ _
    have h1 (e : positivePartnerExponents P.d p) :
        fneg e = (∑ τ, (D.lowColumns j τ : ℝ)) / (p : ℝ) ^ (e : ℕ) := by
      dsimp only [fneg]; rw [← sum_div]
      congr 1; exact sum_congr rfl fun τ _ ↦ congrArg Nat.cast (haS_col τ)
    rw [show fneg = fun e : positivePartnerExponents P.d p ↦
      (∑ τ, (D.lowColumns j τ : ℝ)) / (p : ℝ) ^ (e : ℕ) from funext h1, ← mul_div_assoc]
    exact hasSum_div_pow_positivePartnerExponents (d := P.d) (p := p) (∑ τ, (D.lowColumns j τ : ℝ))
  have hfpos_summable : Summable fpos := D.summable_predictedDivisibility_pos hp j S
  have hfin_le := D.sum_E_le_tsum_predictedDivisibility_pos hp j S
  rw [predictedDivisibility_def]
  have hbody (e : positivePartnerExponents P.d p) :
      (∑ τ, ((((aS τ none : ℝ) / p ^ (e : ℕ) -
          ((∑ i, aS (next e τ) (some i) + aS (next e τ) none : ℕ) : ℝ))⁺ +
        (((∑ i, aS τ (some i) * D.liftBlockHeight j i : ℕ) : ℝ) / p ^ (e : ℕ) -
          ((∑ i, aS (next e τ) (some i) * D.liftBlockHeight j i : ℕ) : ℝ))⁺) -
        ((∑ i, aS τ (some i) : ℕ) : ℝ) / p ^ (e : ℕ))) = fpos e - fneg e := sum_sub_distrib _ _
  simp_rw [hbody]
  rw [hfpos_summable.tsum_sub hfneg_sum.summable, hfneg_sum.tsum_eq, mul_sub]
  have hcancel : v * ((∑ τ, (D.lowColumns j τ : ℝ)) * (gammaPrime P.d p / v)) =
      gammaPrime P.d p * ∑ τ, (D.lowColumns j τ : ℝ) := by
    have hv : v ≠ 0 := piPrimeValuation_pos.ne'; field_simp
  rw [hcancel]
  have hram : (if p = P.d then
      directionDeduction p (D.liftBlockHeight j) aS next (fun _ ↦ false) 0 / 2 else 0) ≤
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
        (2 * (((x * D.b : ℕ) : ℝ) / p / (2 ^ D.e : ℕ))) := by
    split_ifs with hpd
    · dsimp only [next]; rw [hpd]; exact D.directionDeduction_zero_div_two_le hj S
    · positivity
  have hmul := mul_le_mul_of_nonneg_left hfin_le (piPrimeValuation_pos (d := P.d) (p := p)).le
  linarith

/-- The finite collision sum over `E` multiplied by `v(π_p)` is at most `D.collisionSum p.val S`. -/
private theorem mul_sum_collision_le_collisionSum (p : Nat.Primes)
    (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    let E := (Ioo 0 (Nat.clog p.val D.x₁)).filter
      (fun e ↦ p.val = P.d ∨ legendreSym P.d p.val = -1 ∧ Odd e)
    let nextPow : ℕ → (ZMod (P.q₁ (22 * D.e)))ˣ → (ZMod (P.q₁ (22 * D.e)))ˣ :=
      fun e τ ↦ P.placeOfInt (22 * D.e) (-((p.val : ℤ) ^ e)) * τ
    piPrimeValuation P.d p.val * (∑ e ∈ E, ∑ τ,
        if τ ∈ D.aPlaces \ S ∧ nextPow e τ ∈ D.aPlaces \ S then
          ((x * D.b : ℕ) : ℝ) / ((p.val ^ e : ℕ) : ℝ) else 0) ≤
      D.collisionSum p.val S := by
  classical
  intro E nextPow
  have hE_sub : ∀ e ∈ E, e ∈ positivePartnerExponents P.d p.val := fun e he ↦ by
    have he' := mem_filter.mp he
    rw [mem_positivePartnerExponents_iff, mem_partnerExponents_iff]
    exact ⟨he'.2, (mem_Ioo.mp he'.1).1⟩
  have hsum_nonneg : 0 ≤ ∑ e ∈ E, ∑ τ,
      if τ ∈ D.aPlaces \ S ∧ nextPow e τ ∈ D.aPlaces \ S then
        ((x * D.b : ℕ) : ℝ) / ((p.val ^ e : ℕ) : ℝ) else 0 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  refine (mul_le_of_le_one_left hsum_nonneg piPrimeValuation_le_one).trans ?_
  rw [sum_comm, D.collisionSum_def]
  refine sum_le_sum fun τ _ ↦ ?_
  have htsum_summable : Summable (fun e : ℕ ↦
      if D.IsCollision p.val S τ e then ((x * D.b : ℕ) : ℝ) / (p.val : ℝ) ^ e else 0) := by
    have hgeom : Summable (fun e : ℕ ↦ ((x * D.b : ℕ) : ℝ) * ((p.val : ℝ)⁻¹) ^ e) :=
      (summable_geometric_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr p.property.one_lt))).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun e ↦ ?_
    split_ifs
    · rw [inv_pow, div_eq_mul_inv]
    · positivity
  refine (sum_le_sum fun e he ↦ ?_).trans
    (htsum_summable.sum_le_tsum E fun _ _ ↦ by split_ifs <;> positivity)
  by_cases hC : τ ∈ D.aPlaces \ S ∧ nextPow e τ ∈ D.aPlaces \ S
  · have hcoll : D.IsCollision p.val S τ e := D.isCollision_iff.mpr ⟨hE_sub e he, hC.1, hC.2⟩
    simp [hC, hcoll, Nat.cast_pow]
  · simp only [hC, ite_false]
    split_ifs <;> positivity

/-- The erased-row reciprocal sum over `E` multiplied by `v(π_p)` is at most
`γ_p * (#(D.aPlaces ∩ S) * a)`. -/
private theorem mul_sum_erased_le_gammaPrime (p : Nat.Primes)
    (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    let E := (Ioo 0 (Nat.clog p.val D.x₁)).filter
      (fun e ↦ p.val = P.d ∨ legendreSym P.d p.val = -1 ∧ Odd e)
    piPrimeValuation P.d p.val *
        (((D.aPlaces ∩ S).card : ℝ) * ∑ e ∈ E, ((x * D.b : ℕ) : ℝ) / ((p.val ^ e : ℕ) : ℝ)) ≤
      gammaPrime P.d p.val * (((D.aPlaces ∩ S).card : ℝ) * ((x * D.b : ℕ) : ℝ)) := by
  intro E
  have : Fact p.val.Prime := ⟨p.property⟩
  have hE_sub : ∀ e ∈ E, e ∈ positivePartnerExponents P.d p.val := fun e he ↦ by
    have he' := mem_filter.mp he
    rw [mem_positivePartnerExponents_iff, mem_partnerExponents_iff]
    exact ⟨he'.2, (mem_Ioo.mp he'.1).1⟩
  let Esub : Finset (positivePartnerExponents P.d p.val) :=
    E.attach.map ⟨fun e ↦ ⟨e.val, hE_sub e.val e.property⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hE_sum : (∑ e ∈ E, ((x * D.b : ℕ) : ℝ) / ((p.val ^ e : ℕ) : ℝ)) ≤
      ((x * D.b : ℕ) : ℝ) * gammaPrime P.d p.val / piPrimeValuation P.d p.val := by
    have h1 : (∑ e ∈ E, ((x * D.b : ℕ) : ℝ) / ((p.val ^ e : ℕ) : ℝ)) =
        ∑ e ∈ Esub, ((x * D.b : ℕ) : ℝ) / (p.val : ℝ) ^ (e : ℕ) := by
      dsimp only [Esub]
      rw [sum_map]
      simp only [Nat.cast_pow]
      exact (sum_attach E (fun e ↦ ((x * D.b : ℕ) : ℝ) / (p.val : ℝ) ^ e)).symm
    rw [h1, ← (hasSum_div_pow_positivePartnerExponents (d := P.d) (p := p.val)
      ((x * D.b : ℕ) : ℝ)).tsum_eq]
    exact (hasSum_div_pow_positivePartnerExponents (d := P.d) (p := p.val)
      ((x * D.b : ℕ) : ℝ)).summable.sum_le_tsum Esub fun _ _ ↦ by positivity
  have hv_pos : 0 ≤ piPrimeValuation P.d p.val := piPrimeValuation_pos.le
  have hv_ne : piPrimeValuation P.d p.val ≠ 0 := piPrimeValuation_pos.ne'
  calc piPrimeValuation P.d p.val *
          (((D.aPlaces ∩ S).card : ℝ) * ∑ e ∈ E, ((x * D.b : ℕ) : ℝ) / ((p.val ^ e : ℕ) : ℝ))
      ≤ piPrimeValuation P.d p.val * (((D.aPlaces ∩ S).card : ℝ) *
          (((x * D.b : ℕ) : ℝ) * gammaPrime P.d p.val / piPrimeValuation P.d p.val)) := by gcongr
    _ = gammaPrime P.d p.val * (((D.aPlaces ∩ S).card : ℝ) * ((x * D.b : ℕ) : ℝ)) := by field_simp

/-- The total box count at step `j ≤ 2 ^ e` satisfies the cap of `jetCongruenceError_le`. -/
private theorem sum_directionBoxCount_le {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    ∑ τ, directionBoxCount (D.liftBlockHeight j) (D.liftBlockCount j τ) ≤
      2 * (x * D.b) * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ *
        ((3 ^ D.e' + 1 - 2 ^ D.e) + (j + 1) * (5 * 3 ^ D.e' + 1)) := by
  have hcard : (∑ τ, directionBoxCount (D.liftBlockHeight j) (D.liftBlockCount j τ)) =
      ∑ τ, (ThetaLift.liftDiagram (3 ^ D.e' + 1 - 2 ^ D.e) (5 * 3 ^ D.e' + 1) j
        (if τ ∈ D.aPlaces then x * D.b else 0) (D.cutoffWeight τ) ((3 ^ D.e') ^ 8)).card :=
    sum_congr rfl fun τ _ ↦ D.directionBoxCount_liftBlockCount_eq_card_liftDiagram j τ
  have hbox := D.sum_card_liftDiagram_le ∅ hj
  dsimp only at hbox
  have hbox_eq : (∑ τ : (ZMod (P.q₁ (22 * D.e)))ˣ,
      (ThetaLift.liftDiagram (3 ^ D.e' + 1 - 2 ^ D.e) (5 * 3 ^ D.e' + 1) j
        (if τ ∉ (∅ : Finset _) ∧ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 then x * D.b else 0)
        (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁) ((3 ^ D.e') ^ 8)).card) =
      ∑ τ, directionBoxCount (D.liftBlockHeight j) (D.liftBlockCount j τ) := by
    rw [hcard]
    refine sum_congr rfl fun τ _ ↦ ?_
    simp [D.mem_aPlaces, D.cutoffWeight_def]
  rw [hbox_eq] at hbox
  have hnj : (3 ^ D.e' + 1 - 2 ^ D.e) + j * (5 * 3 ^ D.e' + 1) ≤
      (3 ^ D.e' + 1 - 2 ^ D.e) + (j + 1) * (5 * 3 ^ D.e' + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) _
  calc _ ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ *
          ((3 ^ D.e' + 1 - 2 ^ D.e) + j * (5 * 3 ^ D.e' + 1)) * (2 * (x * D.b)) := hbox
    _ ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ *
          ((3 ^ D.e' + 1 - 2 ^ D.e) + (j + 1) * (5 * 3 ^ D.e' + 1)) * (2 * (x * D.b)) := by gcongr
    _ = _ := by ring

/-- The positive-exponent error `v(π_p) * f * (2 * x ^ 60 * #E)` fits inside `f * (a / p / m)`. -/
private theorem mul_delta_error_le {p : Nat.Primes} (hpX : p.val < D.x₁) :
    let E := (Ioo 0 (Nat.clog p.val D.x₁)).filter
      (fun e ↦ p.val = P.d ∨ legendreSym P.d p.val = -1 ∧ Odd e)
    piPrimeValuation P.d p.val *
        ((Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (2 * (x : ℝ) ^ 60 * E.card)) ≤
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
        (((x * D.b : ℕ) : ℝ) / p.val / (2 ^ D.e : ℕ)) := by
  intro E
  have hE_card : E.card ≤ D.x₁ := calc
    E.card ≤ (Ioo 0 (Nat.clog p.val D.x₁)).card := card_filter_le _ _
    _ ≤ Nat.clog p.val D.x₁ := by rw [Nat.card_Ioo]; omega
    _ ≤ D.x₁ := Nat.clog_le_of_le_pow (Nat.lt_pow_self p.property.one_lt).le
  have hprod : 2 * x ^ 60 * D.x₁ * 2 ^ D.e * p.val ≤ x * D.b := calc
    2 * x ^ 60 * D.x₁ * 2 ^ D.e * p.val
        ≤ x * x ^ 60 * D.x₁ * x * D.x₁ := by
          have hx2 : 2 ≤ x := (by decide : 2 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
          have hm : 2 ^ D.e ≤ x := D.chainLength_le_cutoff
          gcongr
    _ = x ^ 62 * D.x₁ ^ 2 := by ring
    _ ≤ D.x₁ * D.x₁ ^ 2 := Nat.mul_le_mul_right _ (D.pow_x_le_x₁_of_le (by decide))
    _ = D.x₁ ^ 3 := by ring
    _ ≤ D.b := D.pow_x₁_le_b_of_le (by decide)
    _ ≤ x * D.b := Nat.le_mul_of_pos_left _ D.x_pos
  have h2delta : 2 * (x : ℝ) ^ 60 * (E.card : ℝ) ≤ ((x * D.b : ℕ) : ℝ) / p.val / (2 ^ D.e : ℕ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ D.e : ℕ)),
      le_div_iff₀ (Nat.cast_pos.mpr p.property.pos)]
    calc 2 * (x : ℝ) ^ 60 * (E.card : ℝ) * (2 ^ D.e : ℕ) * (p.val : ℝ)
        ≤ 2 * (x : ℝ) ^ 60 * (D.x₁ : ℝ) * (2 ^ D.e : ℕ) * (p.val : ℝ) := by gcongr
      _ ≤ ((x * D.b : ℕ) : ℝ) := by exact_mod_cast hprod
  calc piPrimeValuation P.d p.val *
          ((Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (2 * (x : ℝ) ^ 60 * E.card))
      ≤ 1 * ((Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
          (((x * D.b : ℕ) : ℝ) / p.val / (2 ^ D.e : ℕ))) := by
        gcongr; exact piPrimeValuation_le_one
    _ = _ := one_mul _

/-- Four copies of `f * (a / p / m)` plus half the per-lift loss fit inside the per-lift loss. -/
private theorem four_mul_error_add_half_loss_le {p : ℕ} (hp0 : (p : ℝ) ≠ 0) :
    let f : ℝ := (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ)
    let m : ℝ := ((2 ^ D.e : ℕ) : ℝ)
    let a : ℝ := ((x * D.b : ℕ) : ℝ)
    4 * (f * (a / p / m)) + f * a * log (D.b : ℝ) ^ 2 / (2 * m * p) ≤
      f * log (D.b : ℝ) ^ 2 * (a / p) / m := by
  intro f m a
  have h1 : 4 * (f * (a / p / m)) ≤ log (D.b : ℝ) ^ 2 / 2 * (f * (a / p / m)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [D.sixty_four_le_log_b]) (by positivity)
  have h2 : log (D.b : ℝ) ^ 2 / 2 * (f * (a / p / m)) + f * a * log (D.b : ℝ) ^ 2 / (2 * m * p) =
      f * log (D.b : ℝ) ^ 2 * (a / p) / m := by
    have hm0 : m ≠ 0 := by positivity
    field_simp; ring
  linarith

/-- A nonsplit prime `p` either equals `P.d` or has `legendreSym P.d p = -1`. -/
private theorem eq_d_or_legendreSym_eq_neg_one {p : Nat.Primes} (hleg : legendreSym P.d p.val ≠ 1) :
    p.val = P.d ∨ legendreSym P.d p.val = -1 := by
  by_cases hpd : p.val = P.d
  · exact Or.inl hpd
  · right
    have hne0 : ((p.val : ℤ) : ZMod P.d) ≠ 0 := fun h0 ↦ hpd
      ((Nat.prime_dvd_prime_iff_eq P.prime_d p.property).mp
        ((ZMod.natCast_eq_zero_iff p.val P.d).mp (by simpa using h0))).symm
    exact (legendreSym.eq_one_or_neg_one P.d hne0).resolve_left hleg

/-- **The divisibility bound of one lift: only collisions lose.** At a small nonsplit prime `p`
and step `j < 2 ^ D.e`, the divisibility bound `D.divisibilityBound p.val j S` is at least
one lift's share `D.primeGain p / 2 ^ D.e` of the prime gain, minus the collision sum
`D.collisionSum p.val S`, plus the surplus `v(π_p) · #(Φ_a ∩ S) · (x * b / x₁)` from the erased
`a`-places, minus the per-lift loss `f · (log b)² · (x * b / p) / 2 ^ D.e`. -/
theorem le_divisibilityBound {p : Nat.Primes} (hp : p ∈ smallNonsplitPrimes P.d D.x₁)
    {j : ℕ} (hj : j < 2 ^ D.e) (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.primeGain p / (2 ^ D.e : ℕ) - D.collisionSum p.val S +
        piPrimeValuation P.d p.val * ((D.aPlaces ∩ S).card : ℝ) * (((x * D.b : ℕ) : ℝ) / D.x₁) -
        (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * log (D.b : ℝ) ^ 2 *
          (((x * D.b : ℕ) : ℝ) / p.val) / (2 ^ D.e : ℕ) ≤
      D.divisibilityBound p.val j S := by
  obtain ⟨hpX, hleg⟩ := mem_smallNonsplitPrimes.mp hp
  set next : ℕ → (ZMod (P.q₁ (22 * D.e)))ˣ → (ZMod (P.q₁ (22 * D.e)))ˣ :=
    fun n τ ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * τ
  set f : ℝ := (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ)
  set m : ℝ := ((2 ^ D.e : ℕ) : ℝ)
  set a : ℝ := ((x * D.b : ℕ) : ℝ)
  have hgain_div : D.primeGain p / m =
      chainPrimeGain P.d (x * D.b) 1 (3 ^ D.e' + 1 - 2 ^ D.e) D.aPlaces a
        (fun τ ↦ (D.cutoffWeight τ : ℝ)) next p.val := by
    rw [D.primeGain_def, chainPrimeGain_def, chainPrimeGain_def, Nat.cast_one, one_mul,
      mul_div_cancel_left₀ _ (by positivity : m ≠ 0)]
  have hpos := chainPrimeGain_one_le P.d hpX (eq_d_or_legendreSym_eq_neg_one hleg) (x * D.b)
    (3 ^ D.e' + 1 - 2 ^ D.e) D.aPlaces S a ((x : ℝ) ^ 60) (fun τ ↦ (D.cutoffWeight τ : ℝ))
    (fun τ ↦ (D.lowColumns j τ : ℝ)) (fun τ ↦ (D.lowBoxes j τ : ℝ)) next
    (fun σ ↦ (D.cast_cutoffWeight_mem_Icc σ).1) (fun σ ↦ (D.cast_cutoffWeight_mem_Icc σ).2)
    (fun σ ↦ by exact_mod_cast D.lowColumns_le hj.le σ)
    (fun σ ↦ by exact_mod_cast D.mul_cutoffWeight_le_lowBoxes j σ)
    (fun σ ↦ by exact_mod_cast D.lowBoxes_le hj.le σ)
  dsimp only at hpos
  simp_rw [show ∀ e τ, next (p.val ^ e) τ = P.placeOfInt (22 * D.e) (-((p.val : ℤ) ^ e)) * τ by
    intro e τ; simp [next], sum_add_distrib] at hpos
  rw [mul_add, mul_add, mul_add] at hpos
  have hgamma_cols : gammaPrime P.d p.val * ∑ τ, (D.lowColumns j τ : ℝ) ≤ f * (a / p.val / m) := by
    rw [mul_sum]
    exact (sum_le_sum fun τ _ ↦ D.gammaPrime_mul_lowColumns_le p.val hj.le τ).trans_eq
      (by simp only [sum_const, card_univ, nsmul_eq_mul]; rfl)
  have hcong := D.jetCongruenceError_le (p := (p.val : ℝ))
    (n := (3 ^ D.e' + 1 - 2 ^ D.e) + (j + 1) * (5 * 3 ^ D.e' + 1))
    (by exact_mod_cast p.property.two_le) (by exact_mod_cast hpX.le)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _) (D.sum_directionBoxCount_le hj.le)
  have h4u := D.four_mul_error_add_half_loss_le (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have hpred := D.sum_E_sub_le_predictedDivisibility p.property hj.le S
  have hcoll := D.mul_sum_collision_le_collisionSum p S
  have herased := D.mul_sum_erased_le_gammaPrime p S
  have hdelta := D.mul_delta_error_le hpX
  dsimp only at hpred hcoll herased hdelta hcong h4u
  simp_rw [sum_add_distrib] at hpred
  rw [divisibilityBound_def]; dsimp only
  rw [D.sum_directionBoxCount_sub_eraseMarkedColumns j S, hgain_div]
  have hmul_eq : piPrimeValuation P.d p.val * ((D.aPlaces ∩ S).card : ℝ) * (a / D.x₁) =
      piPrimeValuation P.d p.val * (((D.aPlaces ∩ S).card : ℝ) * a / D.x₁) := by ring
  set B := ∑ τ, directionBoxCount (D.liftBlockHeight j) (D.liftBlockCount j τ)
  have hcong' : f * (((3 ^ D.e' + 1 - 2 ^ D.e) + (j + 1) * (5 * 3 ^ D.e' + 1) : ℕ) : ℝ) ^ 3 *
      (1 + logb p.val (max (B : ℝ) 1)) ≤ f * a * log (D.b : ℝ) ^ 2 / (2 * m * p.val) := by
    simpa [f, m, a, B, Nat.cast_mul] using hcong
  rw [hmul_eq]
  linarith

end TauCeti.OneSidedBound.AdmissibleData
