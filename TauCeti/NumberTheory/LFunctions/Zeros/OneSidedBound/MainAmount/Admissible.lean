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
import Mathlib.Order.Interval.Finset.SuccPred
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds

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

/-- The order of differentiation, also used as the cap weight, at a cyclotomic place label. -/
def weight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁

/-- The sparse labels carry weight `b`; all others carry the order `xb/x₁`. -/
theorem weight_def (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.weight τ = if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ := (rfl)

/-- The weight at a sparse place label is the large cutoff. -/
@[simp] theorem weight_of_mem {τ : (ZMod (P.q₁ (22 * D.e)))ˣ} (hτ : τ ∈ D.bPlaces) :
    D.weight τ = D.b := by simp [weight_def, hτ]

/-- The weight outside the sparse set is the full order divided by the second cutoff. -/
@[simp] theorem weight_of_notMem {τ : (ZMod (P.q₁ (22 * D.e)))ˣ} (hτ : τ ∉ D.bPlaces) :
    D.weight τ = x * D.b / D.x₁ := by simp [weight_def, hτ]

/-- All cap weights are between the two chosen orders. -/
theorem weight_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.weight τ ∈ Set.Icc (x * D.b / D.x₁) D.b := by
  rw [weight_def]
  have hx₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  exact (dvd_and_cutoffWeight_mem_Icc _ hx₁ D.order_mul_dvd_b).2

/-- The Legendre-weighted sum at order `y` and place label `τ` with the caps of `D`. -/
noncomputable def primeSum (y : ℝ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
  P.placePrimeSum (22 * D.e) (x * D.b) (fun σ ↦ (D.weight σ : ℝ)) y τ

/-- The prime sum is the capped place sum with ambient cutoff `xb`. -/
theorem primeSum_def (y : ℝ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.primeSum y τ = P.placePrimeSum (22 * D.e) (x * D.b) (fun σ ↦ (D.weight σ : ℝ)) y τ := (rfl)

/-- Order zero gives no contribution to the prime sum. -/
@[simp] theorem primeSum_zero (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : D.primeSum 0 τ = 0 := by
  rw [primeSum_def, P.placePrimeSum_zero _ (fun _ ↦ Nat.cast_nonneg _) _]

/-- At an order between zero and `xb`, only prime powers up to `x₁` can contribute;
consequently the sum is between zero and `4y log x₁`. -/
theorem primeSum_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) {y : ℝ}
    (hy : y ∈ Set.Icc 0 ((x : ℝ) * D.b)) :
    D.primeSum y τ ∈ Set.Icc 0 (4 * y * log D.x₁) := by
  rw [primeSum_def, P.placePrimeSum_def]
  have hdvd : D.x₁ ∣ x * D.b :=
    ((dvd_mul_left _ _).trans D.order_mul_dvd_b).trans (dvd_mul_left _ _)
  have hcap (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : (x : ℝ) * D.b ≤ D.x₁ * D.weight σ := by
    have h := Nat.mul_le_mul_left D.x₁ (D.weight_mem_Icc σ).1
    rw [Nat.mul_div_cancel' hdvd] at h
    exact_mod_cast h
  have hinterval : Icc 1 (x * D.b) = Ioc 0 (x * D.b) :=
    Finset.Icc_succ_left_eq_Ioc 0 _
  rw [hinterval]
  exact sum_prime_weight_mul_max_mem_Icc hy.1 (Nat.one_le_cast.mpr D.x₁_pos)
    (fun n _ ↦ ⟨primeWeight_nonneg P.d 1 n, primeWeight_le_two_mul_vonMangoldt P.d 1 n⟩)
    (fun n _ ↦ hy.2.trans (hcap _))

/-- The coefficient of the derivative order in the logarithmic jet size. -/
noncomputable def jetLogScale : ℝ :=
  log (((D.p₀ : ℝ) * D.p₁) / P.jetScale (P.hostField (22 * D.e)))

/-- The logarithmic jet coefficient is `log(M/Ω)` for the chosen host and auxiliary primes. -/
theorem jetLogScale_def :
    D.jetLogScale = log (((D.p₀ : ℝ) * D.p₁) / P.jetScale (P.hostField (22 * D.e))) := (rfl)

/-- The square of the chain length is at least the short cutoff. -/
theorem cutoff_le_chainLength_sq : x ≤ ((2 : ℕ) ^ D.e) ^ 2 := by
  have h := pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2
  rw [sq_sqrt (Nat.cast_nonneg x)] at h
  exact_mod_cast h

/-- The logarithmic jet coefficient on admissible data is between `20 log b` and `23 log b`. -/
theorem jetLogScale_mem_Icc : D.jetLogScale ∈ Set.Icc (20 * log D.b) (23 * log D.b) := by
  have hdyadic : (2 : ℝ) ^ (22 * D.e) ≤ 2 ^ 22 * (x : ℝ) ^ 11 := calc
    _ = ((2 : ℝ) ^ D.e) ^ 22 := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (2 * √(x : ℝ)) ^ 22 := pow_le_pow_left₀ (by positivity) D.length_mem.2 _
    _ = _ := by
      have hsqrt : (√(x : ℝ)) ^ 22 = (x : ℝ) ^ 11 :=
        (pow_mul (√(x : ℝ)) 2 11).trans
          (congrArg (fun z : ℝ ↦ z ^ 11) (sq_sqrt (Nat.cast_nonneg x)))
      rw [mul_pow, hsqrt]
  have hxb : x ^ 13 ≤ D.b := (pow_le_pow_right₀ D.x_pos (by decide : 13 ≤ 10 ^ 6)).trans
    (D.pow_x_le_x₁.trans ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b))
  have hM₁ : D.b ^ 20 ≤ D.p₀ * D.p₁ := by
    simpa only [← pow_add] using Nat.mul_le_mul D.p₀_mem.1 D.p₁_mem.1
  have hM₂ : D.p₀ * D.p₁ ≤ D.b ^ 22 := by
    simpa only [← pow_add] using Nat.mul_le_mul D.p₀_mem.2 D.p₁_mem.2
  have hM : (D.b : ℝ) ^ 20 ≤ (D.p₀ : ℝ) * D.p₁ ∧ (D.p₀ : ℝ) * D.p₁ ≤ (D.b : ℝ) ^ 22 :=
    ⟨by exact_mod_cast hM₁, by exact_mod_cast hM₂⟩
  rw [jetLogScale_def]
  exact P.log_M_div_jetScale_hostField_mem_Icc D.constant_le D.log_b_pow_le
    D.cutoff_le_chainLength_sq (by rw [Nat.mul_comm, pow_mul]) hdyadic hxb hM

/-- The sum of the logarithmic jet sizes less the prime sums at their respective orders. -/
noncomputable def directionAmount : ℝ :=
  OneSidedBound.directionAmount univ D.weight D.jetLogScale (fun τ ↦ D.primeSum (D.weight τ) τ)

/-- Express the direction amount as a sum over all cyclotomic place labels. -/
theorem directionAmount_def :
    D.directionAmount = ∑ τ, (jetSize D.jetLogScale (D.weight τ) - D.primeSum (D.weight τ) τ) :=
  OneSidedBound.directionAmount_def _ _ _ _

/-- At the cap weight the prime-sum loss is at most the order times `log b`. -/
theorem primeSum_at_weight_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.primeSum (D.weight τ) τ ∈ Set.Icc 0 (D.weight τ * log D.b) := by
  have hx : D.weight τ ≤ x * D.b :=
    (D.weight_mem_Icc τ).2.trans (Nat.le_mul_of_pos_left _ D.x_pos)
  have h := D.primeSum_mem_Icc τ ⟨Nat.cast_nonneg _, by exact_mod_cast hx⟩
  have hlog : 4 * log (D.x₁ : ℝ) ≤ log D.b := calc
    _ ≤ (10 ^ 6 : ℕ) * log (D.x₁ : ℝ) := by gcongr; norm_num
    _ = log ((D.x₁ : ℝ) ^ (10 ^ 6 : ℕ)) := (log_pow _ _).symm
    _ ≤ log D.b := log_le_log (pow_pos (Nat.cast_pos.mpr D.x₁_pos) _)
      (by exact_mod_cast D.pow_x₁_le_b)
  exact ⟨h.1, h.2.trans (by rw [mul_comm (4 : ℝ), mul_assoc]; gcongr)⟩

/-- The sparse places alone give the lower bound; every place is charged at most
`25b log b` in the upper bound. -/
theorem directionAmount_mem_Icc : D.directionAmount ∈
    Set.Icc ((D.b : ℝ) * towerDeg (22 * D.e))
      (25 * (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * D.b * log D.b) := by
  have hlog := log_natCast_nonneg D.b
  have hscale : max 0 (log (D.b : ℝ)) ≤ D.jetLogScale - log D.b := by
    rw [max_eq_right hlog]
    linarith only [D.jetLogScale_mem_Icc.1, hlog]
  exact ⟨mul_le_directionAmount (subset_univ _) (Nat.cast_nonneg _) hscale
      (fun τ hτ ↦ by rw [D.weight_of_mem hτ]) D.towerDeg_le
      (fun τ _ ↦ (D.primeSum_at_weight_mem_Icc τ).2),
    by
      have h := directionAmount_le (s := (univ : Finset (ZMod (P.q₁ (22 * D.e)))ˣ))
        hlog D.jetLogScale_mem_Icc.2 (fun τ _ ↦ Nat.cast_le.mpr (D.weight_mem_Icc τ).2)
        (fun τ _ ↦ (D.primeSum_at_weight_mem_Icc τ).1)
      simpa only [card_univ, directionAmount_def, OneSidedBound.directionAmount_def] using h⟩

/-- The main amount is the direction amount times the chain length and initial rank. -/
noncomputable def mainAmount : ℝ :=
  (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount

/-- The rank factor of the main amount is `mk`, with `m = 2^e` and `k = 3^e' + 1 - m`. -/
theorem mainAmount_def :
    D.mainAmount = (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount := (rfl)

/-- The main amount dominates `x⁴fa`, where `f` counts the places and `a = xb`. -/
theorem le_mainAmount :
    (x : ℝ) ^ 4 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b) ≤ D.mainAmount := by
  have hl : 2 ≤ log (D.b : ℝ) := by linarith only [D.sixty_four_le_log_b]
  have hsep : log (D.b : ℝ) ^ 8 ≤ x :=
    (pow_le_pow_right₀ (by linarith only [hl]) (by decide : 8 ≤ 100)).trans D.log_b_pow_le
  have hx₂ : 2 ≤ x := by
    have h : (2 : ℝ) ≤ x := (le_self_pow₀ (by norm_num) (by decide : 8 ≠ 0)).trans
      ((pow_le_pow_left₀ (by norm_num) hl 8).trans hsep)
    exact_mod_cast h
  have hr : 2 * x ≤ (3 : ℕ) ^ D.e' := calc
    _ ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hx₂
    _ ≤ x ^ 5 := pow_le_pow_right₀ D.x_pos (by decide)
    _ ≤ _ := D.rank_mem.1
  have hk := exp_neg_two_mul_le_sourceRank D.rank_mem.1
    ((Nat.mul_le_mul_left 2 D.chainLength_le_cutoff).trans (hr.trans (Nat.le_add_right _ _)))
  have hF := (P.totient_le_constantBound vacuumBound).trans
    (P.constantBound_le_log vacuumBound D.constant_le)
  have hm : (x : ℝ) ≤ ((2 : ℝ) ^ D.e) ^ 2 := by exact_mod_cast D.cutoff_le_chainLength_sq
  have hmk := mul_pow_five_le_mul_of_separated_scales hl hF hsep (by positivity) hm hk
  rw [mainAmount_def, ZMod.card_units_eq_totient, P.totient_q₁]
  push_cast
  calc
    _ = ((P.q₀.totient : ℝ) * x ^ 5) * ((D.b : ℝ) * towerDeg (22 * D.e)) := by ring
    _ ≤ _ := mul_le_mul hmk D.directionAmount_mem_Icc.1 (by positivity) (by positivity)

/-- In particular the common main amount in the covolume comparison is nonnegative. -/
theorem mainAmount_nonneg : 0 ≤ D.mainAmount := (by positivity : 0 ≤
    (x : ℝ) ^ 4 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b)).trans D.le_mainAmount

end TauCeti.OneSidedBound.AdmissibleData
