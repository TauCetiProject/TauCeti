/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Admissible
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.MainAmount.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RemainingJetSize
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget

/-!
# The main amount on admissible theta-lift data

The logarithmic sizes of the jets, reduced by their prime sums and scaled by the chain
length and source rank, give a common term in the upper and lower covolume bounds.
The sparse labels of weight `b` alone give a lower bound for the sum of the remaining
sizes; the other labels still contribute nonnegatively. In particular, the full main
amount is nonnegative, as required when comparing families of different ranks.

The definitions and estimates follow `New.Data.directionAmount`, `New.Data.mainAmount`
and `New.Data.le_mainAmount` of [lsernau/grh-lean][short-proof], in
`New/Reduction/Data/AdmissibleData.lean` and `New/Reduction/PrimeSums.lean`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Finset Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The sum of the logarithmic jet sizes less the prime sums at their respective orders. -/
noncomputable def directionAmount : ℝ :=
  OneSidedBound.directionAmount univ D.cutoffWeight
    (log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e))))
    (fun τ ↦ P.primeSum D (D.cutoffWeight τ) τ)

/-- Express the direction amount as a sum over all cyclotomic place labels. -/
theorem directionAmount_def :
    D.directionAmount = ∑ τ, (jetSize
      (log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))) (D.cutoffWeight τ) -
        P.primeSum D (D.cutoffWeight τ) τ) :=
  OneSidedBound.directionAmount_def _ _ _ _

/-- The sparse places alone give the lower bound; every place is charged at most
`25b log b` in the upper bound. -/
theorem directionAmount_mem_Icc : D.directionAmount ∈
    Set.Icc ((D.b : ℝ) * towerDeg (22 * D.e))
      (25 * (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * D.b * log D.b) := by
  have hc := D.log_auxiliaryLevel_div_jetScale_mem_Icc
  have hcap (τ σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
      (D.cutoffWeight τ : ℝ) ≤ D.x₁ * D.cutoffWeight σ := by
    have hd : D.x₁ ∣ x * D.b :=
      ((dvd_mul_left D.x₁ _).trans D.order_mul_dvd_b).mul_left x
    have hmul := Nat.mul_le_mul_left D.x₁ (D.cutoffWeight_mem_Icc σ).1
    rw [Nat.mul_div_cancel' hd] at hmul
    exact_mod_cast (D.cutoffWeight_mem_Icc τ).2.trans
      ((Nat.le_mul_of_pos_left _ D.x_pos).trans hmul)
  unfold directionAmount
  simp only [Parameters.primeSum_def, ← cutoffWeight_def, Parameters.placePrimeSum_eq_sum_Ioc]
  simpa only [card_univ] using directionAmount_mem_Icc_of_primeWeight P.d
    (s := univ) (κ := D.cutoffWeight) (N := x * D.b) (X := (D.x₁ : ℝ))
    (fun τ n ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * τ) (subset_univ D.bPlaces)
    (by exact_mod_cast D.x₁_pos) (by
      linarith only [hc.1, log_natCast_nonneg D.b, D.four_mul_log_x₁_le_log_b]) hc.2
    (fun τ _ ↦ Nat.cast_le.mpr (D.cutoffWeight_mem_Icc τ).2)
    (fun τ hτ ↦ by simp [cutoffWeight_def, hτ]) (T := (towerDeg (22 * D.e) : ℝ))
    D.towerDeg_le (fun τ _ n _ ↦ hcap τ (P.placeOfInt (22 * D.e) (-(n : ℤ)) * τ))

/-- The main amount is the direction amount times the chain length and initial rank. -/
noncomputable def mainAmount : ℝ :=
  (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount

/-- The rank factor of the main amount is `mk`, with `m = 2^e` and `k = 3^e' + 1 - m`. -/
theorem mainAmount_def :
    D.mainAmount = (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount := (rfl)

/-- Express the main amount using the capped place prime sums in the row-cost comparison. -/
theorem mainAmount_eq_rank_mul_directionAmount :
    let s := 22 * D.e
    let m := (2 : ℕ) ^ D.e
    let k := (3 : ℕ) ^ D.e' + 1 - m
    let c := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField s))
    D.mainAmount = (m : ℝ) * k * OneSidedBound.directionAmount univ D.cutoffWeight c
      (fun τ ↦ P.placePrimeSum s (x * D.b) (fun σ ↦ (D.cutoffWeight σ : ℝ))
        (D.cutoffWeight τ) τ) := by
  simp only [mainAmount_def, directionAmount, Parameters.primeSum_def, cutoffWeight_def,
    Nat.cast_pow, Nat.cast_ofNat]

/-- The main amount dominates `x⁴fa`, where `f` counts the places and `a = xb`. -/
theorem le_mainAmount :
    (x : ℝ) ^ 4 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b) ≤ D.mainAmount := by
  have hl : 2 ≤ log (D.b : ℝ) := by linarith only [D.sixty_four_le_log_b]
  have hsep : log (D.b : ℝ) ^ 8 ≤ x :=
    (pow_le_pow_right₀ (by linarith only [hl]) (by decide : 8 ≤ 100)).trans D.log_b_pow_le
  have hx₂ : 2 ≤ x := (by decide : 2 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
  have hr : 2 * x ≤ (3 : ℕ) ^ D.e' := calc
    _ ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hx₂
    _ ≤ x ^ 5 := pow_le_pow_right₀ D.x_pos (by decide)
    _ ≤ _ := D.rank_mem.1
  have hk := exp_neg_two_mul_le_sourceRank D.rank_mem.1
    ((Nat.mul_le_mul_left 2 D.chainLength_le_cutoff).trans (hr.trans (Nat.le_add_right _ _)))
  have hF := (P.totient_le_constantBound vacuumBound).trans
    (P.constantBound_le_log vacuumBound D.constant_le)
  have hm : (x : ℝ) ≤ ((2 : ℝ) ^ D.e) ^ 2 := by exact_mod_cast D.chainLength_sq_mem.1
  have hc : 2 * log (D.b : ℝ) ≤ log ((D.p₀ : ℝ) * D.p₁ /
      P.jetScale (P.hostField (22 * D.e))) := by
    linarith only [D.log_auxiliaryLevel_div_jetScale_mem_Icc.1, log_natCast_nonneg D.b]
  have h := le_mul_directionAmount_of_primeWeight P.d
    (s := univ) (t := D.bPlaces) (m := 2 ^ D.e) (k := 3 ^ D.e' + 1 - 2 ^ D.e)
    (fun τ n ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * τ)
    (subset_univ _) D.x_le_x₁_and_x₁_le_b.1
    ((dvd_mul_left D.x₁ _).trans D.order_mul_dvd_b) hl hsep D.four_mul_log_x₁_le_log_b hc
    D.towerDeg_le (by rw [card_univ, ZMod.card_units_eq_totient, P.totient_q₁, mul_comm]) hF
    (by exact_mod_cast hm) hk
  rw [D.mainAmount_eq_rank_mul_directionAmount,
    show D.cutoffWeight = (fun τ ↦ if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁) from
      funext D.cutoffWeight_def]
  simpa only [Parameters.placePrimeSum_eq_sum_Ioc, card_univ] using h

/-- In particular the common main amount in the covolume comparison is nonnegative. -/
theorem mainAmount_nonneg : 0 ≤ D.mainAmount := (by positivity : 0 ≤
    (x : ℝ) ^ 4 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b)).trans D.le_mainAmount

end TauCeti.OneSidedBound.AdmissibleData
