/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Host
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds

/-!
# The main amount on admissible theta-lift data

At each place, subtract the capped prime sum from the logarithmic size of the jet. The
large-weight places alone contribute at least `b * towerDeg s`; the chain length and
source rank then give a lower bound for the main amount used in covolume comparisons.
The caps, logarithmic jet scale, and rank estimates all come from the same admissible datum.

This is the specialization to the actual data of the bounds in `New/Reduction/PrimeSums.lean`
of [lsernau/grh-lean][short-proof], in particular `New.Data.directionAmount_mem_Icc` and
`New.Data.le_mainAmount`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean
-/

public section

open Finset Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The order at a cyclotomic place: `b` on the sparse set, and `xb / x₁` elsewhere. -/
def weight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁

/-- The weight in terms of the two cutoffs. -/
theorem weight_def (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.weight τ = if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ := (rfl)

/-- On the sparse set the derivative order is `b`. -/
@[simp] theorem weight_of_mem {τ : (ZMod (P.q₁ (22 * D.e)))ˣ} (hτ : τ ∈ D.bPlaces) :
    D.weight τ = D.b := by simp [D.weight_def, hτ]

/-- Outside the sparse set the derivative order is `xb / x₁`. -/
@[simp] theorem weight_of_notMem {τ : (ZMod (P.q₁ (22 * D.e)))ˣ} (hτ : τ ∉ D.bPlaces) :
    D.weight τ = x * D.b / D.x₁ := by simp [D.weight_def, hτ]

/-- Every derivative order is between the smaller weight `xb / x₁` and `b`. -/
theorem weight_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.weight τ ∈ Set.Icc (x * D.b / D.x₁) D.b := by
  rw [D.weight_def]
  exact (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces)
    ((Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁) D.order_mul_dvd_b).2

/-- The capped prime sum at order `y`, with cutoff `xb` and the weights of the datum. -/
noncomputable def primeSum (y : ℝ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
  P.placePrimeSum (22 * D.e) (x * D.b) (fun σ ↦ D.weight σ) y τ

/-- Express the prime sum using the capped sum on cyclotomic labels. -/
theorem primeSum_def (y : ℝ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.primeSum y τ = P.placePrimeSum (22 * D.e) (x * D.b) (fun σ ↦ D.weight σ) y τ := (rfl)

/-- The separation of the cutoffs bounds `4 log x₁` by `log b`. -/
theorem four_mul_log_x₁_le : 4 * log (D.x₁ : ℝ) ≤ log (D.b : ℝ) := by
  have hpow : (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) ≤ (D.b : ℝ) := by
    exact_mod_cast D.pow_x₁_le_b
  have h := log_le_log (pow_pos (Nat.cast_pos.mpr D.x₁_pos) _) hpow
  rw [log_pow] at h
  norm_num at h
  linarith only [h, log_natCast_nonneg D.x₁]

/-- At nonnegative order `y ≤ xb`, the second cutoff bounds the prime sum by `4y log x₁`. -/
theorem primeSum_mem_Icc {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ (x : ℝ) * D.b)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : D.primeSum y τ ∈ Set.Icc 0 (y * (4 * log D.x₁)) := by
  have hdiv : D.x₁ ∣ x * D.b :=
    ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).mul_left x
  rw [D.primeSum_def]
  refine P.placePrimeSum_mem_Icc τ hy (Nat.one_le_cast.mpr D.x₁_pos) le_rfl fun n _ ↦ hy'.trans ?_
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr <| (Nat.mul_div_cancel' hdiv).symm.le.trans
    (Nat.mul_le_mul_left _ (D.weight_mem_Icc (P.placeOfInt (22 * D.e) (-(n : ℤ)) * τ)).1)

/-- At nonnegative order `y ≤ xb`, the prime sum costs at most `y log b`. -/
theorem primeSum_le {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ (x : ℝ) * D.b)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : D.primeSum y τ ≤ y * log D.b :=
  (D.primeSum_mem_Icc hy hy' τ).2.trans (mul_le_mul_of_nonneg_left D.four_mul_log_x₁_le hy)

/-- The logarithmic coefficient in the jet size: `log (p₀p₁ / Ω)` for the datum's host. -/
noncomputable def jetLogScale : ℝ :=
  log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))

/-- Express the jet coefficient through the level and the archimedean scale of the host. -/
theorem jetLogScale_def :
    D.jetLogScale = log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e))) := (rfl)

/-- The jet coefficient lies between `20 log b` and `23 log b` on admissible data. -/
theorem jetLogScale_mem_Icc : D.jetLogScale ∈ Set.Icc (20 * log D.b) (23 * log D.b) := by
  have hm := (sqrt_le_left (by positivity)).mp D.length_mem.1
  have hm' : x ≤ ((2 : ℕ) ^ D.e) ^ 2 := by exact_mod_cast hm
  have hdyadic := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ D.e) D.length_mem.2 22
  have hsq : √(x : ℝ) ^ 22 = (x : ℝ) ^ 11 := calc
    _ = (√(x : ℝ) ^ 2) ^ 11 := pow_mul _ 2 11
    _ = _ := by rw [sq_sqrt (Nat.cast_nonneg x)]
  rw [mul_pow, hsq, ← pow_mul'] at hdyadic
  have hxb := (pow_le_pow_right₀ D.x_pos (by decide : 13 ≤ 10 ^ 6)).trans D.pow_x_le_x₁
  have hx₁b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b
  have haux {p : ℕ} (hp : p ∈ Set.Icc (D.b ^ 10) (D.b ^ 11)) :
      (p : ℝ) ∈ Set.Icc ((D.b : ℝ) ^ 10) ((D.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hp := haux D.p₀_mem
  have hq := haux D.p₁_mem
  rw [D.jetLogScale_def]
  refine P.log_M_div_jetScale_hostField_mem_Icc D.constant_le D.log_b_pow_le hm'
    (pow_mul' 2 22 D.e).symm.le hdyadic (hxb.trans hx₁b) ⟨?_, ?_⟩
  · simpa only [← pow_add] using mul_le_mul hp.1 hq.1 (by positivity) (by positivity)
  · simpa only [← pow_add] using mul_le_mul hp.2 hq.2 (by positivity) (by positivity)

/-- For orders `j ≤ b²`, the jet size lies between `20j log b` and `25j log b`. -/
theorem jetSize_mem_Icc {j : ℕ} (hj : j ≤ D.b ^ 2) :
    jetSize D.jetLogScale j ∈ Set.Icc (20 * j * log D.b) (25 * j * log D.b) :=
  OneSidedBound.jetSize_mem_Icc (by exact_mod_cast hj)
    D.jetLogScale_mem_Icc.1 D.jetLogScale_mem_Icc.2

/-- The order at each place is at most the full order `xb`. -/
theorem weight_le (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : D.weight τ ≤ x * D.b :=
  (D.weight_mem_Icc τ).2.trans (Nat.le_mul_of_pos_left _ D.x_pos)

/-- The net jet size at a place is between one and twenty-five times its weight times `log b`. -/
theorem jetSize_sub_primeSum_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    jetSize D.jetLogScale (D.weight τ) - D.primeSum (D.weight τ) τ ∈
      Set.Icc (D.weight τ * log D.b) (25 * D.weight τ * log D.b) := by
  have hj := D.jetSize_mem_Icc ((D.weight_mem_Icc τ).2.trans (Nat.le_self_pow (by decide) _))
  have hτ : (D.weight τ : ℝ) ≤ (x : ℝ) * D.b := by exact_mod_cast D.weight_le τ
  have hp := D.primeSum_mem_Icc (Nat.cast_nonneg _) hτ τ
  have hle := D.primeSum_le (Nat.cast_nonneg _) hτ τ
  have h₀ : 0 ≤ (D.weight τ : ℝ) * log D.b := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  exact ⟨by linarith only [hj.1, hle, h₀], by linarith only [hj.2, hp.1]⟩

/-- The sum of the jet sizes minus the prime sums at the derivative orders of all places. -/
noncomputable def directionAmount : ℝ :=
  OneSidedBound.directionAmount univ D.weight D.jetLogScale (fun τ ↦ D.primeSum (D.weight τ) τ)

/-- Express the direction amount as a sum of the net jet sizes at the places. -/
theorem directionAmount_def :
    D.directionAmount = ∑ τ, (jetSize D.jetLogScale (D.weight τ) - D.primeSum (D.weight τ) τ) :=
  OneSidedBound.directionAmount_def ..

/-- The sparse set contributes at least `b * towerDeg s` to the net jet size. -/
theorem le_directionAmount : (D.b : ℝ) * towerDeg (22 * D.e) ≤ D.directionAmount := by
  refine mul_le_directionAmount (l := log D.b) (subset_univ D.bPlaces) (Nat.cast_nonneg _)
    ?_ (fun τ hτ ↦ by simp [hτ]) D.towerDeg_le fun τ _ ↦ ?_
  · have h := D.jetLogScale_mem_Icc.1
    have h₀ := log_natCast_nonneg D.b
    exact max_le (by linarith) (by linarith)
  · exact D.primeSum_le (Nat.cast_nonneg _) (by exact_mod_cast D.weight_le τ) τ

/-- The net jet size is at most `25 b log b` per cyclotomic place. -/
theorem directionAmount_le : D.directionAmount ≤
    25 * (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * D.b * log D.b := by
  refine OneSidedBound.directionAmount_le (s := univ) (log_natCast_nonneg _) D.jetLogScale_mem_Icc.2
    (fun τ _ ↦ Nat.cast_le.mpr (D.weight_mem_Icc τ).2) fun τ _ ↦ ?_
  rw [D.primeSum_def]
  exact P.placePrimeSum_nonneg _ _ _ _

/-- The main amount in the covolume comparison is the direction amount times the length
of the chain and the initial rank. -/
noncomputable def mainAmount : ℝ :=
  (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount

/-- The main amount in terms of the dyadic chain length and ternary target rank. -/
theorem mainAmount_def : D.mainAmount =
    (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount := (rfl)

/-- The main amount is at least `x⁴ · f · (xb)`, with `f` the number of cyclotomic places. -/
theorem le_mainAmount :
    (x : ℝ) ^ 4 * (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) ≤
      D.mainAmount := by
  have hL := D.sixty_four_le_log_b
  have hsep : log (D.b : ℝ) ^ 8 ≤ (x : ℝ) :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ log (D.b : ℝ)) (by decide)).trans D.log_b_pow_le
  have hm := (sqrt_le_left (by positivity)).mp D.length_mem.1
  have hmHi := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ D.e) D.length_mem.2 2
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)] at hmHi
  have hmHi' : ((2 : ℕ) ^ D.e) ^ 2 ≤ 4 * x := by exact_mod_cast hmHi
  have hlogx := (le_self_pow₀ (by linarith : 1 ≤ log (D.b : ℝ)) (by decide : 8 ≠ 0)).trans hsep
  have hx : 4 ≤ x := by exact_mod_cast (by linarith only [hL, hlogx] : (4 : ℝ) ≤ x)
  have hk := hundred_mul_chainLength_le_sourceRank hx hmHi' D.rank_mem.1
  have hr : 2 * (2 : ℕ) ^ D.e ≤ 3 ^ D.e' + 2 := calc
    _ ≤ 100 * (2 : ℕ) ^ D.e := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 3 ^ D.e' + 1 - 2 ^ D.e := hk
    _ ≤ 3 ^ D.e' + 1 := Nat.sub_le ..
    _ ≤ _ := Nat.le_succ _
  have hk' := exp_neg_two_mul_le_sourceRank D.rank_mem.1 hr
  have hϕ := (P.totient_le_constantBound vacuumBound).trans (P.constantBound_le_log _ D.constant_le)
  have hrank := mul_pow_five_le_mul_of_separated_scales (by linarith) hϕ hsep (by positivity) hm hk'
  rw [D.mainAmount_def, ZMod.card_units_eq_totient, P.totient_q₁, Nat.cast_mul]
  calc
    _ = ((P.q₀.totient : ℝ) * (x : ℝ) ^ 5) * ((D.b : ℝ) * towerDeg (22 * D.e)) := by ring
    _ ≤ _ := mul_le_mul hrank D.le_directionAmount (by positivity)
      ((by positivity : 0 ≤ (P.q₀.totient : ℝ) * (x : ℝ) ^ 5).trans hrank)

/-- The common main term in the upper and lower covolume bounds is nonnegative. -/
theorem mainAmount_nonneg : 0 ≤ D.mainAmount :=
  D.le_mainAmount.trans' (by positivity)

end TauCeti.OneSidedBound.AdmissibleData
