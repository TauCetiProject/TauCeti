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
# Prime sums and jet costs on admissible theta-lift data

Subtract the prime sum, which measures a divisibility contribution, from the logarithmic
size of a jet. At the sparse places the derivative order is the large weight `b`; at the other
places it is `xb / x₁`. Both weights cut off the prime sum at `x₁` for orders at most `xb`.
The sum of the remaining costs, multiplied by the number of lifts and the source rank,
is the common main amount in the upper and lower covolume bounds.

The normalization is that of `New.Data.directionAmount` and `New.Data.mainAmount` in
[lsernau/grh-lean, `New/Reduction/PrimeSums.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean
-/

public section

open Finset Real Set
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The order at a place: `b` on the sparse set, and `xb / x₁` elsewhere. -/
def weight (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁

/-- The two values of the weight, distinguished by membership in the sparse set. -/
theorem weight_def (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.weight σ = if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ := (rfl)

/-- The weight at a sparse place is the large cutoff. -/
@[simp] theorem weight_of_mem_bPlaces {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : σ ∈ D.bPlaces) : D.weight σ = D.b := by simp [weight_def, hσ]

/-- The weight off the sparse set corresponds to the second cutoff. -/
@[simp] theorem weight_of_notMem_bPlaces {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : σ ∉ D.bPlaces) : D.weight σ = x * D.b / D.x₁ := by simp [weight_def, hσ]

/-- The weight lies between the two derivative orders. -/
theorem weight_mem_Icc (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.weight σ ∈ Set.Icc (x * D.b / D.x₁) D.b := by
  have hx : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  rw [weight_def]
  exact (dvd_and_cutoffWeight_mem_Icc _ hx D.order_mul_dvd_b).2

/-- The real lower bound on the weights; the smaller weight is an exact quotient. -/
theorem div_le_weight (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (x : ℝ) * D.b / D.x₁ ≤ D.weight σ := by
  have hdiv : D.x₁ ∣ x * D.b :=
    ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).mul_left x
  rw [← Nat.cast_mul, ← Nat.cast_div_charZero hdiv]
  exact Nat.cast_le.mpr (D.weight_mem_Icc σ).1

/-- The prime sum at a specified order and place of the datum, with ambient cutoff `xb`. -/
noncomputable def primeSum (y : ℝ) (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
  P.placePrimeSum (22 * D.e) (x * D.b) (fun τ ↦ D.weight τ) y σ

/-- Read the prime sum in cyclotomic unit coordinates with the weights of the datum. -/
theorem primeSum_def (y : ℝ) (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.primeSum y σ = P.placePrimeSum (22 * D.e) (x * D.b) (fun τ ↦ D.weight τ) y σ := (rfl)

/-- A zero-order jet has no prime-sum contribution. -/
@[simp] theorem primeSum_zero (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : D.primeSum 0 σ = 0 := by
  rw [primeSum_def, P.placePrimeSum_zero _ (fun σ ↦ Nat.cast_nonneg (D.weight σ))]

/-- The nonnegative von Mangoldt weights give a nonnegative prime sum at every order. -/
theorem primeSum_nonneg (y : ℝ) (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : 0 ≤ D.primeSum y σ := by
  rw [primeSum_def]
  exact P.placePrimeSum_nonneg ..

/-- For nonnegative orders at most `xb`, the second cutoff controls the prime sum. -/
theorem primeSum_mem_Icc (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) {y : ℝ}
    (hy₀ : 0 ≤ y) (hy : y ≤ (x : ℝ) * D.b) :
    D.primeSum y σ ∈ Icc 0 (4 * y * log D.x₁) := by
  have hX : (0 : ℝ) < D.x₁ := Nat.cast_pos.mpr D.x₁_pos
  rw [primeSum_def, mul_comm 4 y, mul_assoc]
  refine P.placePrimeSum_mem_Icc σ hy₀ (Nat.one_le_cast.mpr D.x₁_pos) le_rfl fun _ _ ↦
    hy.trans ?_
  rw [mul_comm (D.x₁ : ℝ)]
  exact (div_le_iff₀ hX).mp (D.div_le_weight _)

/-- The separation of the cutoffs bounds the sum by the positive part of `y` times `log b`. -/
theorem primeSum_le_max_mul_log (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) {y : ℝ}
    (hy : y ≤ (x : ℝ) * D.b) : D.primeSum y σ ≤ max y 0 * log D.b := by
  have hlog : 4 * log (D.x₁ : ℝ) ≤ log D.b := by
    have h := log_le_log (pow_pos (Nat.cast_pos.mpr D.x₁_pos) (10 ^ 6))
      (by exact_mod_cast D.pow_x₁_le_b : (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) ≤ D.b)
    rw [log_pow] at h
    norm_num at h
    linarith [log_natCast_nonneg D.x₁]
  have hmax : max y 0 ≤ (x : ℝ) * D.b := max_le hy (by positivity)
  calc
    D.primeSum y σ ≤ D.primeSum (max y 0) σ := by
      simp only [primeSum_def]
      exact P.placePrimeSum_monotone _ _ σ (le_max_left y 0)
    _ ≤ 4 * max y 0 * log D.x₁ :=
      (D.primeSum_mem_Icc σ (le_max_right _ _) hmax).2
    _ = max y 0 * (4 * log D.x₁) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (le_max_right _ _)

/-- The logarithm of the product of the auxiliary primes divided by the host's jet scale. -/
noncomputable def jetLogScale : ℝ :=
  log (((D.p₀ : ℝ) * D.p₁) / P.jetScale (P.hostField (22 * D.e)))

/-- The logarithmic coefficient in the jet-size formula for this datum. -/
theorem jetLogScale_def :
    D.jetLogScale = log (((D.p₀ : ℝ) * D.p₁) / P.jetScale (P.hostField (22 * D.e))) := (rfl)

private theorem cutoff_le_sq_chainLength : (x : ℝ) ≤ ((2 : ℝ) ^ D.e) ^ 2 := by
  simpa only [sq_sqrt (Nat.cast_nonneg x)] using pow_le_pow_left₀ (sqrt_nonneg _) D.length_mem.1 2

/-- The auxiliary primes and host discriminant bound the logarithmic jet scale. -/
theorem jetLogScale_mem_Icc : D.jetLogScale ∈ Icc (20 * log D.b) (23 * log D.b) := by
  have hm₂ : ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * x := calc
    _ ≤ (2 * √(x : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) D.length_mem.2 2
    _ = _ := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)]; norm_num
  have hdyadic : (2 : ℝ) ^ (22 * D.e) ≤ 2 ^ 22 * (x : ℝ) ^ 11 := calc
    _ = (((2 : ℝ) ^ D.e) ^ 2) ^ 11 := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ ≤ (4 * (x : ℝ)) ^ 11 := pow_le_pow_left₀ (by positivity) hm₂ 11
    _ = _ := by rw [mul_pow]; norm_num
  have hxb : x ^ 13 ≤ D.b := (pow_le_pow_right₀ D.x_pos (by decide)).trans
    (D.pow_x_le_x₁.trans ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b))
  have hM : (D.p₀ : ℝ) * D.p₁ ∈ Icc ((D.b : ℝ) ^ 20) ((D.b : ℝ) ^ 22) := by
    have h₀ := D.p₀_mem
    have h₁ := D.p₁_mem
    refine ⟨?_, ?_⟩
    · rw [show (20 : ℕ) = 10 + 10 by decide, pow_add]
      exact_mod_cast Nat.mul_le_mul h₀.1 h₁.1
    · rw [show (22 : ℕ) = 11 + 11 by decide, pow_add]
      exact_mod_cast Nat.mul_le_mul h₀.2 h₁.2
  rw [jetLogScale_def]
  exact P.log_M_div_jetScale_hostField_mem_Icc D.constant_le D.log_b_pow_le
    (m := 2 ^ D.e) (by exact_mod_cast D.cutoff_le_sq_chainLength)
    (by rw [← pow_mul, Nat.mul_comm]) hdyadic hxb hM

/-- The jet-size bounds on this datum hold through order `b²`, before subtracting prime sums. -/
theorem jetSize_mem_Icc {j : ℕ} (hj : j ≤ D.b ^ 2) :
    jetSize D.jetLogScale j ∈ Icc (20 * j * log D.b) (25 * j * log D.b) :=
  OneSidedBound.jetSize_mem_Icc (by exact_mod_cast hj)
    D.jetLogScale_mem_Icc.1 D.jetLogScale_mem_Icc.2

/-- The remaining size at each place is between one and twenty-five times its weight
multiplied by `log b`. -/
theorem jetSize_sub_primeSum_mem_Icc (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    jetSize D.jetLogScale (D.weight σ) - D.primeSum (D.weight σ) σ ∈
      Icc (D.weight σ * log D.b) (25 * D.weight σ * log D.b) := by
  have hweight := (D.weight_mem_Icc σ).2
  have hj : D.weight σ ≤ x * D.b := hweight.trans (Nat.le_mul_of_pos_left _ D.x_pos)
  have hs := D.jetSize_mem_Icc (hweight.trans (Nat.le_self_pow (by decide) _))
  have hj' : (D.weight σ : ℝ) ≤ (x : ℝ) * D.b := by exact_mod_cast hj
  have hp := D.primeSum_le_max_mul_log σ hj'
  rw [max_eq_left (Nat.cast_nonneg _)] at hp
  have h₀ : 0 ≤ (D.weight σ : ℝ) * log D.b := by positivity
  exact ⟨by linarith only [hs.1, hp, h₀],
    (sub_le_self _ (D.primeSum_nonneg _ σ)).trans hs.2⟩

/-- The total remaining cost summed over all cyclotomic place labels. -/
noncomputable def directionAmount : ℝ :=
  OneSidedBound.directionAmount univ D.weight D.jetLogScale (fun σ ↦ D.primeSum (D.weight σ) σ)

/-- The direction amount is the sum of the individual jet costs after subtraction. -/
theorem directionAmount_def :
    D.directionAmount = ∑ σ, (jetSize D.jetLogScale (D.weight σ) - D.primeSum (D.weight σ) σ) := by
  rw [directionAmount, OneSidedBound.directionAmount_def]

/-- There are enough sparse places for their contributions alone to pay for `b` times the
number of class-one places. The upper bound counts every place at its maximal weight. -/
theorem directionAmount_mem_Icc : D.directionAmount ∈ Icc (D.b * (towerDeg (22 * D.e) : ℝ))
    (25 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * (D.b : ℝ) * log D.b) := by
  have hj (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : (D.weight σ : ℝ) ≤ (x : ℝ) * D.b := by
    exact_mod_cast (D.weight_mem_Icc σ).2.trans (Nat.le_mul_of_pos_left _ D.x_pos)
  have h₀ := log_natCast_nonneg D.b
  have hc := D.jetLogScale_mem_Icc
  have hP (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : D.primeSum (D.weight σ) σ ≤
      (D.weight σ : ℝ) * log D.b := by
    simpa only [max_eq_left (Nat.cast_nonneg _)] using D.primeSum_le_max_mul_log σ (hj σ)
  refine ⟨?_, ?_⟩
  · rw [directionAmount]
    exact mul_le_directionAmount (subset_univ D.bPlaces) (Nat.cast_nonneg _)
      (max_le (by linarith only [hc.1, h₀]) (by linarith only [hc.1, h₀]))
      (fun σ hσ ↦ by rw [D.weight_of_mem_bPlaces hσ]) D.towerDeg_le (fun σ _ ↦ hP σ)
  · rw [directionAmount]
    simpa only [card_univ] using directionAmount_le (s := univ) h₀ hc.2
      (fun σ _ ↦ Nat.cast_le.mpr (D.weight_mem_Icc σ).2)
      (fun σ _ ↦ D.primeSum_nonneg _ σ)

/-- The main amount charges the direction cost once for each lift and each source row. -/
noncomputable def mainAmount : ℝ :=
  (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount

/-- Expand the main amount as the rank-scaled direction amount. -/
theorem mainAmount_def : D.mainAmount =
    (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount := (rfl)

/-- The contribution from the sparse places, after rank scaling, gives a lower bound for
the main amount at the actual admissible datum. -/
theorem le_mainAmount :
    (x : ℝ) ^ 4 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b) ≤ D.mainAmount := by
  have hL : 2 ≤ log (D.b : ℝ) := (by norm_num : (2 : ℝ) ≤ 64).trans D.sixty_four_le_log_b
  have hsep : log (D.b : ℝ) ^ 8 ≤ (x : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by decide)).trans D.log_b_pow_le
  have hk : exp (-2) * (x : ℝ) ^ 5 ≤ ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) := by
    apply exp_neg_two_mul_le_sourceRank D.rank_mem.1
    have h₂ : 2 * x ≤ x ^ 5 := by
      have hx : 2 ≤ x := by
        have : (2 : ℝ) ≤ x := (le_self_pow₀ (by norm_num) (by decide : (8 : ℕ) ≠ 0)).trans
          ((pow_le_pow_left₀ (by norm_num) hL 8).trans hsep)
        exact_mod_cast this
      calc
        2 * x ≤ x ^ 2 := by rw [sq]; gcongr
        _ ≤ x ^ 5 := pow_le_pow_right₀ D.x_pos (by decide)
    exact (Nat.mul_le_mul_left _ D.chainLength_le_cutoff).trans
      (h₂.trans (D.rank_mem.1.trans (Nat.le_add_right _ _)))
  have hF := (P.totient_le_constantBound vacuumBound).trans
    (P.constantBound_le_log vacuumBound D.constant_le)
  have hrank := mul_pow_five_le_mul_of_separated_scales hL hF hsep (by positivity)
    D.cutoff_le_sq_chainLength hk
  rw [mainAmount_def]
  calc
    _ = (P.q₀.totient * (x : ℝ) ^ 5) * (D.b * (towerDeg (22 * D.e) : ℝ)) := by
      rw [ZMod.card_units_eq_totient, P.totient_q₁, Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul hrank D.directionAmount_mem_Icc.1 (by positivity) (by positivity)

/-- The main amount is nonnegative, as required in the covolume comparison. -/
theorem mainAmount_nonneg : 0 ≤ D.mainAmount :=
  (by positivity : 0 ≤ (x : ℝ) ^ 4 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ *
    ((x : ℝ) * D.b)).trans D.le_mainAmount

end TauCeti.OneSidedBound.AdmissibleData
