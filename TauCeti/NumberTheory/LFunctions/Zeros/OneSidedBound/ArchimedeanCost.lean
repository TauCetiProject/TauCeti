/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DivisibilityNormalization
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Char
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetExcess
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ModOne
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# Archimedean jet cost after subtracting the level contribution

The long rows of a theta-lift chain cost a factorial at every place of base class one.
The level prime pays for the excess of this cost over the expected prime sum. The exact
log-weighted sum of the local gains then expresses the reference jet cost in terms of the
same prime remainder and direction amount that occur in the covolume comparison.

The estimates follow `New.Data.mul_jetSize_sub_mainPrimeSum_sub_le`,
`New.Data.two_mul_sum_gain_mul_log` and `New.Data.chainSize_sub_le` in
[lsernau/grh-lean, `New/UpperBound/Size/ArchimedeanSize.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public noncomputable section

open Finset NumberField Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "a" => (x * D.b : ℕ)
local notation "m₀" => (2 ^ D.e : ℕ)
local notation "k₀" => (3 ^ D.e' + 1 - 2 ^ D.e : ℕ)
local notation "s" => (22 * D.e)
local notation "Φ" => (ZMod (P.q₁ s))ˣ
local notation "Φa" => (univ.filter fun τ : Φ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1)
local notation "κ" => (fun τ : Φ ↦ ite (τ ∈ D.bPlaces) D.b (a / D.x₁))
local notation "κℝ" => (fun τ : Φ ↦ (κ τ : ℝ))
local notation "M" => ((D.p₀ : ℝ) * D.p₁)
local notation "C" => (log (M / P.jetScale (P.hostField s)))
local notation "B" => (log (M * rootDiscr (P.hostField s) / (2 * π)))
local notation "L" => (log (D.b : ℝ))
local notation "μ" => ((∑ τ : Φ, log (κℝ τ)) / Fintype.card Φ)
local notation "c₁" => (Complex.re (logDerivMean P.d 1 1))
local notation "main₁" => ((a : ℝ) * (log (a : ℝ) - μ + c₁))
local notation "primeSum" => (P.placePrimeSum s a κℝ)
local notation "gains" => (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p.val : ℝ))

/-- The modulus-one constant in the expected prime sum is the same quadratic
logarithmic derivative correction that enters the CM jet scale. -/
private theorem log_jet_ratio_eq : C = B + 1 + c₁ := by
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.prime_p₀.pos) (Nat.cast_pos.mpr D.prime_p₁.pos)
  have hrd : 0 < rootDiscr (P.hostField s) :=
    zero_lt_one.trans_le (TauCeti.NumberField.one_le_rootDiscr _)
  have hπ : 0 < (2 : ℝ) * π := by positivity
  have hd : P.d ≠ 2 := by
    intro h
    simpa [h] using P.d_mod_eight
  rw [log_div hM.ne' (P.jetScale_pos _).ne', P.log_jetScale,
    log_div (mul_pos hM hrd).ne' hπ.ne', log_mul hM.ne' hrd.ne',
    logDerivMean_modOne_at_one P.d hd, P.jetLogCorrection_def,
    jacobiChar_eq_ringHomComp_quadraticChar]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  ring

/-- The level contribution pays for the excess of the long-row jet costs over their
expected prime sums, up to `32 * a * log b` per class-one place. -/
theorem mul_jetSize_sub_mainPrimeSum_sub_le :
    (m₀ : ℝ) * (jetSize C a - main₁) - (a : ℝ) * log (D.N : ℝ) ≤ 32 * (a : ℝ) * L := by
  have ha : x * D.b ≤ D.b ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ ((Nat.le_self_pow (by decide) x).trans
      (D.pow_x_le_x₁.trans ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b)))
  have hB : B ≤ 23 * L := by
    have hpos : 0 < M * rootDiscr (P.hostField s) :=
      mul_pos (mul_pos (Nat.cast_pos.mpr D.prime_p₀.pos) (Nat.cast_pos.mpr D.prime_p₁.pos))
        (zero_lt_one.trans_le (TauCeti.NumberField.one_le_rootDiscr _))
    have hp₀ : (D.p₀ : ℝ) ≤ (D.b : ℝ) ^ 11 := by exact_mod_cast D.p₀_mem.2
    have hp₁ : (D.p₁ : ℝ) ≤ (D.b : ℝ) ^ 11 := by exact_mod_cast D.p₁_mem.2
    calc
      _ ≤ log ((D.b : ℝ) ^ 23) := by
        apply log_le_log (div_pos hpos (by positivity))
        have hπ : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
        apply (div_le_self hpos.le hπ).trans
        have h23 : (23 : ℕ) = (11 + 11) + 1 := rfl
        rw [h23, pow_succ, pow_add]
        exact mul_le_mul (by gcongr) D.rootDiscr_hostField_le_b
          (zero_lt_one.trans_le (TauCeti.NumberField.one_le_rootDiscr _)).le (by positivity)
      _ = _ := by rw [log_pow]; norm_num
  have hN := D.log_N_mem.1
  rw [ThetaLift.logLevelMin_def, Fintype.expect_eq_sum_div_card] at hN
  rw [jetSize_def, D.log_jet_ratio_eq]
  apply OneSidedBound.mul_jetSize_sub_mainPrimeSum_sub_le (D.chainLength_le_cutoff.trans
    (Nat.le_mul_of_pos_right _ D.b_pos)) (by linarith [D.sixty_four_le_log_b]) _ hB hN
  simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat] using
    log_le_log (Nat.cast_pos.mpr (Nat.mul_pos D.x_pos D.b_pos)) (Nat.cast_le.mpr ha)

/-- Twice the logarithmically weighted gain over the small nonsplit primes recovers the
prime sums of the long rows and all the direction rows. -/
theorem two_mul_sum_primeGain_mul_log :
    2 * gains = (m₀ : ℝ) * ((∑ τ ∈ Φa, primeSum (a : ℝ) τ) +
      (k₀ : ℝ) * ∑ τ : Φ, primeSum (κℝ τ) τ) := by
  have hx₁a : D.x₁ ≤ a := ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b).trans
    (Nat.le_mul_of_pos_left _ D.x_pos)
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hdiv : D.x₁ ∣ a := ((dvd_mul_left D.x₁ (P.q₁ s)).trans D.order_mul_dvd_b).mul_left x
  have hc : ((a / D.x₁ : ℕ) : ℝ) = (a : ℝ) / D.x₁ := Nat.cast_div_charZero hdiv
  have hb : (a : ℝ) / D.x₁ ≤ D.b := by
    rw [← hc]
    exact_mod_cast (dvd_and_cutoffWeight_mem_Icc False hxx₁ D.order_mul_dvd_b).2.2
  have hκ (τ : Φ) : (a : ℝ) / D.x₁ ≤ κℝ τ := by
    dsimp only
    split_ifs <;> first | exact hb | exact hc.ge
  have hκ' (τ : Φ) : κℝ τ ≤ (a : ℝ) := by
    dsimp only
    have h := (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces) hxx₁ D.order_mul_dvd_b).2.2
    exact_mod_cast h.trans (Nat.le_mul_of_pos_left _ D.x_pos)
  let F : ℕ → ℝ := fun p ↦ chainPrimeGain P.d a m₀ k₀ Φa (a : ℝ) κℝ
    (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ) p * log p
  have hF : gains = ∑ p ∈ (Nat.primesLE a).filter
      (fun p : ℕ ↦ (p : ℝ) < D.x₁ ∧ legendreSym P.d p ≠ 1), F p := by
    refine sum_bij (fun p _ ↦ p.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
    · intro p hp
      obtain ⟨hlt, hχ⟩ := mem_smallNonsplitPrimes.mp hp
      rw [mem_filter, Nat.mem_primesLE, Nat.cast_lt]
      exact ⟨⟨hlt.le.trans hx₁a, p.property⟩, hlt, hχ⟩
    · intro p hp
      rw [mem_filter, Nat.mem_primesLE, Nat.cast_lt] at hp
      exact ⟨⟨p, hp.1.2⟩, mem_smallNonsplitPrimes.mpr hp.2, rfl⟩
    · intro p _
      simp only [F, D.primeGain_def, Nat.cast_mul]
  rw [hF]
  simpa only [F, Parameters.placePrimeSum_def] using
    two_mul_sum_smallNonsplit_chainPrimeGain_mul_log P.d (A := a) (m := m₀) (k := k₀) (S := Φa)
      (next := fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ)
      (Nat.cast_pos.mpr D.x₁_pos) (Nat.cast_nonneg a) hκ hκ'

/-- The gains cancel the prime sums subtracted in the main amount and in the total
remainder. The balance is the expected long-row prime sum plus the direction jet costs. -/
theorem mainAmount_sub_add_two_mul_sum_primeGain :
    (m₀ : ℝ) * (k₀ : ℝ) * directionAmount univ κ C (fun τ ↦ primeSum (κℝ τ) τ) -
      (m₀ : ℝ) * P.totalRemainder s D.bPlaces a (a : ℝ) x D.x₁ + 2 * gains =
    (m₀ : ℝ) * (card Φa * main₁ + (k₀ : ℝ) * ∑ τ : Φ, jetSize C (κ τ)) := by
  have hcast : ∀ τ : Φ, κℝ τ = if τ ∈ D.bPlaces then (a : ℝ) / x else (a : ℝ) / D.x₁ := by
    have hdiv : D.x₁ ∣ a := ((dvd_mul_left D.x₁ (P.q₁ s)).trans D.order_mul_dvd_b).mul_left x
    intro τ
    dsimp only
    split_ifs
    · simp [Nat.cast_mul, D.x_pos.ne', mul_comm (x : ℝ)]
    · exact Nat.cast_div_charZero hdiv
  have hrem : P.totalRemainder s D.bPlaces a (a : ℝ) x D.x₁ =
      (∑ τ ∈ Φa, primeSum (a : ℝ) τ) - card Φa * main₁ := by
    rw [P.totalRemainder_def, ← funext hcast, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hrem, D.two_mul_sum_primeGain_mul_log, directionAmount_def, sum_sub_distrib]
  ring

/-- Subtracting the level contribution from the reference jet cost leaves the rank-scaled
net direction cost, minus the weighted prime remainder, plus the weighted gain and an
error of at most `32 * f * a * log b`. -/
theorem chain_size_sub_le :
    (m₀ : ℝ) * (card Φa * jetSize C a + (k₀ : ℝ) * ∑ τ : Φ, jetSize C (κ τ)) -
      card Φa * (a : ℝ) * log (D.N : ℝ) ≤
    (m₀ : ℝ) * (k₀ : ℝ) * directionAmount univ κ C (fun τ ↦ primeSum (κℝ τ) τ) -
      (m₀ : ℝ) * P.totalRemainder s D.bPlaces a (a : ℝ) x D.x₁ +
      2 * gains + 32 * Fintype.card Φ * (a : ℝ) * L := by
  have hexcess := mul_le_mul_of_nonneg_left D.mul_jetSize_sub_mainPrimeSum_sub_le
    (Nat.cast_nonneg (card Φa) : 0 ≤ (card Φa : ℝ))
  have hcard : (card Φa : ℝ) ≤ Fintype.card Φ := by exact_mod_cast card_le_univ Φa
  have herr := mul_le_mul_of_nonneg_right hcard
    (by positivity : 0 ≤ 32 * (a : ℝ) * L)
  rw [D.mainAmount_sub_add_two_mul_sum_primeGain]
  linarith only [hexcess, herr]

end TauCeti.OneSidedBound.AdmissibleData
