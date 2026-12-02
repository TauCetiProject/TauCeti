/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds

/-!
# The main amount on admissible theta-lift data

At each place the logarithmic size of a jet is offset by the capped prime sum at
that jet's order. The sum of these differences, multiplied by the number of
lifts and the number of direction rows, is the common term in the upper and
lower covolume bounds. The sparse large-weight places alone supply a quantitative
lower bound for this term.

The normalization and bounds follow `New.Data.directionAmount_mem_Icc` and
`New.Data.le_mainAmount` in [lsernau/grh-lean, `New/Reduction/PrimeSums.lean`][prime-sums].

[prime-sums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean
-/

public noncomputable section

open Finset Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The order on the sparse set is `b`; off it, the order is chosen to give the second cutoff. -/
def cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁

/-- The two values of the cutoff weight. -/
theorem cutoffWeight_def (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.cutoffWeight τ = if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ := (rfl)

/-- A sparse place has the large weight. -/
@[simp] theorem cutoffWeight_of_mem {τ : (ZMod (P.q₁ (22 * D.e)))ˣ} (hτ : τ ∈ D.bPlaces) :
    D.cutoffWeight τ = D.b := by simp [cutoffWeight_def, hτ]

/-- The order at any other place is the full order divided by the second cutoff. -/
@[simp] theorem cutoffWeight_of_notMem {τ : (ZMod (P.q₁ (22 * D.e)))ˣ} (hτ : τ ∉ D.bPlaces) :
    D.cutoffWeight τ = x * D.b / D.x₁ := by simp [cutoffWeight_def, hτ]

/-- The capped prime sum on the admissible data, with each cap read at the destination place. -/
def primeSum (y : ℝ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
  P.placePrimeSum (22 * D.e) (x * D.b) (fun u ↦ D.cutoffWeight u) y τ

/-- The prime sum uses the full cutoff `xb` and the two-valued weight function. -/
theorem primeSum_def (y : ℝ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.primeSum y τ = P.placePrimeSum (22 * D.e) (x * D.b) (fun u ↦ D.cutoffWeight u) y τ := (rfl)

/-- The logarithm of the ratio of the principal level to the host jet scale. -/
def jetLogScale : ℝ := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))

/-- The logarithmic coefficient of the jet order in the size bound. -/
theorem jetLogScale_def :
    D.jetLogScale = log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e))) := (rfl)

/-- The aggregate size remaining after accounting for the divisibility in one direction. -/
def directionAmount : ℝ :=
  OneSidedBound.directionAmount univ D.cutoffWeight D.jetLogScale
    (fun τ ↦ D.primeSum (D.cutoffWeight τ) τ)

/-- The direction amount is the sum of jet sizes less prime sums at the base orders. -/
theorem directionAmount_def :
    D.directionAmount = ∑ τ, (jetSize D.jetLogScale (D.cutoffWeight τ) -
      D.primeSum (D.cutoffWeight τ) τ) := by
  unfold directionAmount
  rw [OneSidedBound.directionAmount_def]

/-- The full direction cost, with one contribution per lift and per direction row. -/
def mainAmount : ℝ :=
  (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount

/-- The chain length and source rank multiply the direction amount. -/
theorem mainAmount_def :
    D.mainAmount = (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount := (rfl)

private theorem cutoff_le_chainLength_sq : (x : ℝ) ≤ ((2 : ℝ) ^ D.e) ^ 2 := by
  simpa only [sq_sqrt (Nat.cast_nonneg x)] using
    pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2

/-- Each cutoff weight lies between the smaller weight and the weight on the sparse set. -/
theorem cutoffWeight_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.cutoffWeight τ ∈ Set.Icc (x * D.b / D.x₁) D.b := by
  rw [D.cutoffWeight_def]
  have hx₁ := (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x).trans D.pow_x_le_x₁
  exact (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces) hx₁ D.order_mul_dvd_b).2

/-- The logarithmic coefficient lies between `20 log b` and `23 log b`. -/
theorem jetLogScale_mem_Icc : D.jetLogScale ∈ Set.Icc (20 * log D.b) (23 * log D.b) := by
  rw [D.jetLogScale_def]
  have hm : x ≤ ((2 : ℕ) ^ D.e) ^ 2 := by exact_mod_cast D.cutoff_le_chainLength_sq
  have hdyadic : (2 : ℝ) ^ (22 * D.e) ≤ 2 ^ 22 * (x : ℝ) ^ 11 := calc
    _ = ((2 : ℝ) ^ D.e) ^ 22 := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (2 * √(x : ℝ)) ^ 22 := pow_le_pow_left₀ (by positivity) D.length_mem.2 _
    _ = _ := by
      rw [mul_pow, show (22 : ℕ) = 2 * 11 by decide, pow_mul (√(x : ℝ)), sq_sqrt (by positivity)]
  have hxb : x ^ 13 ≤ D.b := by
    calc
      x ^ 13 ≤ x ^ (10 ^ 6 : ℕ) := pow_le_pow_right₀ D.x_pos (by decide)
      _ ≤ D.x₁ := D.pow_x_le_x₁
      _ ≤ D.x₁ ^ (10 ^ 6 : ℕ) := Nat.le_self_pow (by decide) _
      _ ≤ D.b := D.pow_x₁_le_b
  have haux {p : ℕ} (hp : p ∈ Set.Icc (D.b ^ 10) (D.b ^ 11)) :
      (p : ℝ) ∈ Set.Icc ((D.b : ℝ) ^ 10) ((D.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hM : (D.p₀ : ℝ) * D.p₁ ∈ Set.Icc ((D.b : ℝ) ^ 20) ((D.b : ℝ) ^ 22) := by
    have h₀ := haux D.p₀_mem
    have h₁ := haux D.p₁_mem
    exact ⟨by simpa only [← pow_add] using mul_le_mul h₀.1 h₁.1 (by positivity) (by positivity),
      by simpa only [← pow_add] using mul_le_mul h₀.2 h₁.2 (by positivity) (by positivity)⟩
  exact P.log_M_div_jetScale_hostField_mem_Icc D.constant_le D.log_b_pow_le hm
    (by rw [← pow_mul, Nat.mul_comm]) hdyadic hxb hM

/-- At every nonnegative order up to `xb`, the prime sum is at most the order times `log b`. -/
theorem primeSum_mem_Icc {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ (x : ℝ) * D.b)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : D.primeSum y τ ∈ Set.Icc 0 (y * log D.b) := by
  rw [D.primeSum_def]
  have hlogs : 4 * log (D.x₁ : ℝ) ≤ log D.b := by
    by_cases h : log (D.x₁ : ℝ) ≤ 2
    · linarith [D.sixty_four_le_log_b]
    · have hp : (4 : ℝ) ≤ log (D.x₁ : ℝ) ^ 5 :=
        (by norm_num : (4 : ℝ) ≤ 2 ^ 5).trans
          (pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 5)
      exact (by simpa only [pow_succ] using
        mul_le_mul_of_nonneg_right hp (log_natCast_nonneg D.x₁) :
          4 * log (D.x₁ : ℝ) ≤ log (D.x₁ : ℝ) ^ 6).trans D.log_x₁_pow_le
  have hdiv : D.x₁ ∣ x * D.b :=
    ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).mul_left x
  refine P.placePrimeSum_mem_Icc τ hy (Nat.one_le_cast.mpr D.x₁_pos) hlogs fun n _ ↦ hy'.trans ?_
  exact_mod_cast (Nat.mul_div_cancel' hdiv).symm.trans_le
    (Nat.mul_le_mul_left _ (D.cutoffWeight_mem_Icc (P.placeOfInt _ (-(n : ℤ)) * τ)).1)

private theorem primeSum_cutoffWeight_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.primeSum (D.cutoffWeight τ) τ ∈ Set.Icc 0 ((D.cutoffWeight τ : ℝ) * log D.b) :=
  D.primeSum_mem_Icc (Nat.cast_nonneg _) (by
    exact_mod_cast (D.cutoffWeight_mem_Icc τ).2.trans (Nat.le_mul_of_pos_left _ D.x_pos)) τ

/-- The sparse places pay for the lower bound on the direction amount, and every place
contributes at most `25 b log b` to its upper bound. -/
theorem directionAmount_mem_Icc :
    D.directionAmount ∈ Set.Icc ((D.b : ℝ) * towerDeg (22 * D.e))
      (25 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * D.b * log D.b) := by
  have hscale := D.jetLogScale_mem_Icc
  have hb := log_natCast_nonneg D.b
  have hκ (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : (D.cutoffWeight τ : ℝ) ≤ D.b :=
    Nat.cast_le.mpr (D.cutoffWeight_mem_Icc τ).2
  refine ⟨mul_le_directionAmount (t := D.bPlaces) (subset_univ _) (Nat.cast_nonneg D.b)
    (max_le (by linarith [hscale.1]) (by linarith [hscale.1])) (fun τ hτ ↦ by simp [hτ])
    D.towerDeg_le (fun τ _ ↦ (D.primeSum_cutoffWeight_mem_Icc τ).2), ?_⟩
  simpa only [card_univ, directionAmount] using OneSidedBound.directionAmount_le (s := univ)
    hb hscale.2 (fun τ _ ↦ hκ τ) (fun τ _ ↦ (D.primeSum_cutoffWeight_mem_Icc τ).1)

/-- The main amount is at least `x⁴ · f · (xb)`, where `f` is the number of cyclotomic
place labels. No upper or lower bound on any automorphic form is needed. -/
theorem le_mainAmount :
    (x : ℝ) ^ 4 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b) ≤ D.mainAmount := by
  have hb := D.sixty_four_le_log_b
  have hpow : log (D.b : ℝ) ^ 8 ≤ x :=
    (pow_le_pow_right₀ (by linarith) (by decide : 8 ≤ (100 : ℕ))).trans D.log_b_pow_le
  have hF := (P.totient_le_constantBound vacuumBound).trans
    (P.constantBound_le_log vacuumBound D.constant_le)
  have hrank := mul_pow_five_le_mul_of_separated_scales (by linarith [hb]) hF hpow
    (by positivity) D.cutoff_le_chainLength_sq
    (exp_neg_two_mul_le_sourceRank (m := (2 : ℕ) ^ D.e) D.rank_mem.1 (by
      have hm := D.chainLength_le_cutoff
      have hx : 2 * x ≤ x ^ 5 + 2 := by
        rcases eq_or_ne x 1 with rfl | hx
        · decide
        have hx₂ : 2 ≤ x := by have := D.x_pos; omega
        have hsq := Nat.mul_le_mul_right x hx₂
        have hp : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ D.x_pos (by decide)
        nlinarith only [hsq, hp]
      have hr := D.rank_mem.1
      omega))
  have hcard : (univ : Finset (ZMod (P.q₁ (22 * D.e)))ˣ).card =
      P.q₀.totient * towerDeg (22 * D.e) := by
    rw [card_univ, ZMod.card_units_eq_totient, P.totient_q₁, mul_comm]
  have hc : 2 * log D.b ≤ D.jetLogScale := by linarith [D.jetLogScale_mem_Icc.1]
  simpa only [card_univ, mainAmount_def, directionAmount] using
    le_rank_mul_directionAmount (s := univ) (subset_univ D.bPlaces) hc
      (fun τ hτ ↦ (D.cutoffWeight_of_mem hτ).ge) D.towerDeg_le
      (fun τ _ ↦ (D.primeSum_cutoffWeight_mem_Icc τ).2) hcard hrank

/-- The common term in the comparisons of covolumes is nonnegative. -/
theorem mainAmount_nonneg : 0 ≤ D.mainAmount := by
  refine le_trans ?_ D.le_mainAmount
  positivity

end TauCeti.OneSidedBound.AdmissibleData
