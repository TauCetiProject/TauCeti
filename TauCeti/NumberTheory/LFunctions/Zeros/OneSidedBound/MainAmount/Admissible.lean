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

The main amount is the logarithmic size of the jets in the direction rows of a theta-lift
chain, less the divisibility measured by the capped prime sums. On admissible data, the
sparse set of places with the larger weight contributes enough to give a quantitative lower
bound. In particular, the common main term in the upper and lower covolume bounds is
nonnegative.

The normalization and bounds follow `New.Data.directionAmount_mem_Icc` and
`New.Data.le_mainAmount` in [grh-lean, `New/Reduction/PrimeSums.lean`][prime-sums].

[prime-sums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean
-/

public section

open Finset Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The order of the direction jet, with the larger weight at the sparse places. -/
def weight (v : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  if v ∈ D.bPlaces then D.b else x * D.b / D.x₁

/-- The sparse places carry the larger jet order. -/
@[simp] theorem weight_of_mem {v : (ZMod (P.q₁ (22 * D.e)))ˣ} (hv : v ∈ D.bPlaces) :
    D.weight v = D.b := by simp [weight, hv]

/-- Away from the sparse places, the jet order is the smaller cutoff weight. -/
@[simp] theorem weight_of_notMem {v : (ZMod (P.q₁ (22 * D.e)))ˣ} (hv : v ∉ D.bPlaces) :
    D.weight v = x * D.b / D.x₁ := by simp [weight, hv]

/-- The weight lies between the smaller weight and `b`. -/
theorem weight_mem_Icc (v : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.weight v ∈ Set.Icc (x * D.b / D.x₁) D.b :=
  (dvd_and_cutoffWeight_mem_Icc (v ∈ D.bPlaces)
    ((Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁) D.order_mul_dvd_b).2

/-- The logarithmic coefficient of the jet order at the principal level. -/
noncomputable def logJetScale : ℝ :=
  log (((D.p₀ : ℝ) * D.p₁) / P.jetScale (P.hostField (22 * D.e)))

/-- The jet-size coefficient is the logarithm of the principal level divided by the host scale. -/
theorem logJetScale_def :
    D.logJetScale = log (((D.p₀ : ℝ) * D.p₁) / P.jetScale (P.hostField (22 * D.e))) := (rfl)

/-- Admissibility bounds the logarithmic jet-size coefficient by the large cutoff. -/
theorem logJetScale_mem_Icc :
    D.logJetScale ∈ Set.Icc (20 * log (D.b : ℝ)) (23 * log (D.b : ℝ)) := by
  have hm : x ≤ ((2 : ℕ) ^ D.e) ^ 2 := by
    have h := pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2
    rw [sq_sqrt (Nat.cast_nonneg x)] at h
    exact_mod_cast h
  have hm' : ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * (x : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity) D.length_mem.2 2
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)] at h
    norm_num at h ⊢
    exact h
  have hs : ((2 : ℕ) ^ D.e) ^ 22 ≤ 2 ^ (22 * D.e) := by rw [← pow_mul, Nat.mul_comm]
  have hdyadic : (2 : ℝ) ^ (22 * D.e) ≤ 2 ^ 22 * (x : ℝ) ^ 11 := by
    calc
      _ = (((2 : ℝ) ^ D.e) ^ 2) ^ 11 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ (4 * (x : ℝ)) ^ 11 := pow_le_pow_left₀ (by positivity) hm' _
      _ = _ := by rw [mul_pow]; norm_num
  have hxb : x ^ 13 ≤ D.b :=
    (pow_le_pow_right₀ D.x_pos (by decide : 13 ≤ 10 ^ 6)).trans
      (D.pow_x_le_x₁.trans ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b))
  have hM : (D.p₀ : ℝ) * D.p₁ ∈ Set.Icc ((D.b : ℝ) ^ 20) ((D.b : ℝ) ^ 22) := by
    have hlo := Nat.mul_le_mul D.p₀_mem.1 D.p₁_mem.1
    have hhi := Nat.mul_le_mul D.p₀_mem.2 D.p₁_mem.2
    rw [← pow_add] at hlo hhi
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact P.log_M_div_jetScale_hostField_mem_Icc D.constant_le D.log_b_pow_le hm hs hdyadic hxb hM

/-- The capped prime sum at order `y` using the weights and overall cutoff of the datum. -/
noncomputable def primeSum (y : ℝ) (v : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
  P.placePrimeSum (22 * D.e) (x * D.b) (fun u ↦ D.weight u) y v

/-- The prime sum is the cyclotomic-place sum with cap given by the datum's jet weights. -/
theorem primeSum_def (y : ℝ) (v : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.primeSum y v = P.placePrimeSum (22 * D.e) (x * D.b) (fun u ↦ D.weight u) y v := (rfl)

/-- The cap is at least `x * b / x₁` even at the larger-weight places. -/
private theorem order_le_cutoff_mul_weight (v : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (x : ℝ) * D.b ≤ D.x₁ * D.weight v := by
  have hdiv : D.x₁ ∣ x * D.b :=
    ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).mul_left x
  have h := Nat.mul_le_mul_left D.x₁ (D.weight_mem_Icc v).1
  rw [Nat.mul_div_cancel' hdiv] at h
  exact_mod_cast h

/-- The separation of the two larger cutoffs pays for the logarithmic prime-sum bound. -/
private theorem four_mul_log_second_le : 4 * log (D.x₁ : ℝ) ≤ log (D.b : ℝ) := by
  have hp : (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) ≤ (D.b : ℝ) := by exact_mod_cast D.pow_x₁_le_b
  have h := log_le_log (pow_pos (Nat.cast_pos.mpr D.x₁_pos) _) hp
  rw [log_pow] at h
  norm_num at h
  linarith [log_natCast_nonneg D.x₁]

/-- At every place, orders `0 ≤ y ≤ x*b` contribute nonnegative prime sums bounded by
`4y log x₁`. The lower bound on the weights limits all contributing prime powers to `x₁`. -/
theorem primeSum_mem_Icc (v : (ZMod (P.q₁ (22 * D.e)))ˣ) {y : ℝ}
    (hy : 0 ≤ y) (ha : y ≤ (x : ℝ) * D.b) :
    D.primeSum y v ∈ Set.Icc 0 (y * (4 * log (D.x₁ : ℝ))) := by
  rw [D.primeSum_def]
  exact P.placePrimeSum_mem_Icc v hy (Nat.one_le_cast.mpr D.x₁_pos) le_rfl
    (fun _ _ ↦ ha.trans (D.order_le_cutoff_mul_weight _))

/-- The order times `log b` also bounds the prime sum, by separation of the cutoffs. -/
theorem primeSum_le (v : (ZMod (P.q₁ (22 * D.e)))ˣ) {y : ℝ}
    (hy : 0 ≤ y) (ha : y ≤ (x : ℝ) * D.b) : D.primeSum y v ≤ y * log (D.b : ℝ) :=
  (D.primeSum_mem_Icc v hy ha).2.trans (mul_le_mul_of_nonneg_left D.four_mul_log_second_le hy)

/-- At every integral order up to `b²`, the logarithmic jet size is between
`20j log b` and `25j log b`. -/
theorem jetSize_mem_Icc {j : ℕ} (hj : j ≤ D.b ^ 2) :
    jetSize D.logJetScale j ∈ Set.Icc (20 * j * log (D.b : ℝ)) (25 * j * log (D.b : ℝ)) := by
  have hc := D.logJetScale_mem_Icc
  exact OneSidedBound.jetSize_mem_Icc (by exact_mod_cast hj) hc.1 hc.2

/-- The accumulated jet size in the direction rows, less the prime sums at those orders. -/
noncomputable def directionAmount : ℝ :=
  OneSidedBound.directionAmount univ D.weight D.logJetScale (fun v ↦ D.primeSum (D.weight v) v)

/-- The direction amount is the sum over all cyclotomic place labels. -/
theorem directionAmount_def :
    D.directionAmount = ∑ v, (jetSize D.logJetScale (D.weight v) - D.primeSum (D.weight v) v) :=
  OneSidedBound.directionAmount_def ..

/-- After subtracting the prime sum, each direction contributes between `κ log b`
and `25κ log b`, where `κ` is its jet order. -/
theorem jetSize_sub_primeSum_mem_Icc (v : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    jetSize D.logJetScale (D.weight v) - D.primeSum (D.weight v) v ∈
      Set.Icc (D.weight v * log (D.b : ℝ)) (25 * D.weight v * log (D.b : ℝ)) := by
  have hκ := (D.weight_mem_Icc v).2
  have hκa : D.weight v ≤ x * D.b := hκ.trans (Nat.le_mul_of_pos_left _ D.x_pos)
  have hP := D.primeSum_le v (Nat.cast_nonneg _) (by exact_mod_cast hκa)
  have hP₀ := (D.primeSum_mem_Icc v (Nat.cast_nonneg _) (by exact_mod_cast hκa)).1
  have hJ := D.jetSize_mem_Icc (hκ.trans (Nat.le_self_pow (by decide : 2 ≠ 0) D.b))
  have hn : 0 ≤ (D.weight v : ℝ) * log (D.b : ℝ) := by positivity
  exact ⟨by linarith only [hJ.1, hP, hn], (sub_le_self _ hP₀).trans hJ.2⟩

/-- The direction amount is at least `b` times the tower degree, by summing just the
large-weight places. The upper bound sums over all host places. -/
theorem directionAmount_mem_Icc :
    D.directionAmount ∈ Set.Icc ((D.b : ℝ) * towerDeg (22 * D.e))
      (25 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * (D.b : ℝ) * log (D.b : ℝ)) := by
  rw [directionAmount]
  have hc := D.logJetScale_mem_Icc
  have hb := log_natCast_nonneg D.b
  have hscale : max 0 (log (D.b : ℝ)) ≤ D.logJetScale - log (D.b : ℝ) := by
    rw [max_eq_right hb]
    linarith [hc.1]
  refine ⟨mul_le_directionAmount (subset_univ _) (Nat.cast_nonneg _) hscale
    (fun v hv ↦ Nat.cast_le.mpr (D.weight_of_mem hv).ge) D.towerDeg_le (fun v _ ↦ ?_), ?_⟩
  · have hv := (D.weight_mem_Icc v).2.trans (Nat.le_mul_of_pos_left D.b D.x_pos)
    exact D.primeSum_le v (Nat.cast_nonneg _) (by exact_mod_cast hv)
  · rw [← card_univ]
    refine directionAmount_le hb hc.2 (fun v _ ↦ Nat.cast_le.mpr (D.weight_mem_Icc v).2) ?_
    intro v _
    rw [D.primeSum_def]
    exact P.placePrimeSum_nonneg _ _ _ _

/-- The direction amount counted once for each source rank and each lift in the chain. -/
noncomputable def mainAmount : ℝ :=
  ((2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ)) * D.directionAmount

/-- The main amount is the direction amount multiplied by the chain length and source rank. -/
theorem mainAmount_def :
    D.mainAmount = ((2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ)) * D.directionAmount :=
  (rfl)

/-- The weights on the sparse set and the separated ranks provide a lower bound for the
main amount on actual admissible data. -/
theorem le_mainAmount :
    (x : ℝ) ^ 4 * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b) ≤ D.mainAmount := by
  have hL : 2 ≤ log (D.b : ℝ) := (by norm_num : (2 : ℝ) ≤ 64).trans D.sixty_four_le_log_b
  have hsep : log (D.b : ℝ) ^ 8 ≤ (x : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by decide : 8 ≤ 100)).trans D.log_b_pow_le
  have hF : (P.q₀.totient : ℝ) ≤ log (D.b : ℝ) :=
    (P.totient_le_constantBound vacuumBound).trans
      (P.constantBound_le_log vacuumBound D.constant_le)
  have hm : (x : ℝ) ≤ ((2 : ℝ) ^ D.e) ^ 2 := by
    simpa only [sq_sqrt (Nat.cast_nonneg x)] using
      pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2
  have hx : 2 ≤ x := by
    have hlogx : log (D.b : ℝ) ≤ (x : ℝ) :=
      (le_self_pow₀ (by linarith) (by decide : 100 ≠ 0)).trans D.log_b_pow_le
    have : (2 : ℝ) ≤ x := hL.trans hlogx
    exact_mod_cast this
  have hxr : 2 * x ≤ (3 : ℕ) ^ D.e' := calc
    _ ≤ x ^ 2 := by rw [sq]; gcongr
    _ ≤ x ^ 5 := pow_le_pow_right₀ D.x_pos (by decide)
    _ ≤ _ := D.rank_mem.1
  have hk := exp_neg_two_mul_le_sourceRank (m := 2 ^ D.e) D.rank_mem.1
    ((Nat.mul_le_mul_left 2 D.chainLength_le_cutoff).trans (hxr.trans (Nat.le_add_right _ _)))
  have hrank := mul_pow_five_le_mul_of_separated_scales hL hF hsep (by positivity) hm hk
  rw [D.mainAmount_def, ZMod.card_units_eq_totient, P.totient_q₁, Nat.cast_mul]
  calc
    _ = (P.q₀.totient * (x : ℝ) ^ 5) * (D.b * (towerDeg (22 * D.e) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul hrank D.directionAmount_mem_Icc.1 (by positivity) (by positivity)

/-- The common main amount in the two covolume bounds is nonnegative. -/
theorem mainAmount_nonneg : 0 ≤ D.mainAmount :=
  le_trans (by positivity) D.le_mainAmount

end TauCeti.OneSidedBound.AdmissibleData
