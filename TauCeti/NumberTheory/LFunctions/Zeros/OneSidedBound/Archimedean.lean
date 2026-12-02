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
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetExcess
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ModOne
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# The reference jet cost of a theta-lift chain

The lower endpoint of the level window pays for the excess of the long jets over their
expected prime sum. The prime gains recover the capped prime sums, so after subtracting the
level contribution from the reference jet cost, the remaining terms are the direction cost,
the signed remainder, the prime gains and an explicit error. This gives the exponent estimate
used to bound the archimedean size of the composite lift.

The comparison follows `New.Data.chainSize_sub_le` in `New/UpperBound/Size/ArchimedeanSize.lean`
of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open Finset NumberField Real
open scoped BigOperators

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The expected prime sum for a long row, at order `x * b`, with the logarithmic mean
of the integral cutoff weights subtracted. -/
noncomputable def mainPrimeSum : ℝ :=
  ((x * D.b : ℕ) : ℝ) * (log (x * D.b : ℕ) -
    (𝔼 τ : (ZMod (P.q₁ (22 * D.e)))ˣ, log (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ)) +
    (logDerivMean P.d 1 1).re)

/-- Express the expected sum in terms of the two weights and the modulus-one constant. -/
theorem mainPrimeSum_def : D.mainPrimeSum =
    ((x * D.b : ℕ) : ℝ) * (log (x * D.b : ℕ) -
      (𝔼 τ : (ZMod (P.q₁ (22 * D.e)))ˣ, log (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ)) +
      (logDerivMean P.d 1 1).re) := (rfl)

private theorem weight_cast_eq (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    ((if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) : ℝ) =
      if τ ∈ D.bPlaces then (x : ℝ) * D.b / x else (x : ℝ) * D.b / D.x₁ := by
  have hdiv : D.x₁ ∣ x * D.b :=
    ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).mul_left x
  split_ifs
  · rw [mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr D.x_pos.ne')]
  · rw [Nat.cast_div_charZero hdiv, Nat.cast_mul]

/-- For the actual normalization primes, twice the log-weighted gain is the sum of the
long-row and direction-row prime sums, each charged once for every lift. -/
theorem two_mul_sum_primeGain_mul_log :
    let s := 22 * D.e
    let A := univ.filter fun τ : (ZMod (P.q₁ s))ˣ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1
    let κ : (ZMod (P.q₁ s))ˣ → ℕ := fun τ ↦ if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁
    2 * (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p.val : ℝ)) =
      (2 : ℝ) ^ D.e * ((∑ τ ∈ A, P.placePrimeSum s (x * D.b) (fun u ↦ κ u) (x * D.b : ℕ) τ) +
        ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) *
          ∑ τ, P.placePrimeSum s (x * D.b) (fun u ↦ κ u) (κ τ) τ) := by
  intro s A κ
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hxb : D.x₁ ≤ D.b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b
  have hcut : D.x₁ ≤ x * D.b := hxb.trans (Nat.le_mul_of_pos_left _ D.x_pos)
  have hlo (τ) : (x : ℝ) * D.b / D.x₁ ≤ (κ τ : ℝ) := by
    rw [D.weight_cast_eq τ]
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr D.x_pos)
        (Nat.cast_le.mpr hxx₁)
    · exact le_rfl
  have hhi (τ) : (κ τ : ℝ) ≤ (x : ℝ) * D.b := by
    rw [D.weight_cast_eq τ]
    split_ifs
    · exact div_le_self (by positivity) (Nat.one_le_cast.mpr D.x_pos)
    · exact div_le_self (by positivity) (Nat.one_le_cast.mpr D.x₁_pos)
  let e : Nat.Primes ↪ ℕ := Function.Embedding.subtype Nat.Prime
  let gain (p : ℕ) := chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e)
    A ((x : ℝ) * D.b) (fun u ↦ κ u) (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ) p
  have hset : (smallNonsplitPrimes P.d D.x₁).map e =
      (Nat.primesLE (x * D.b)).filter (fun p : ℕ ↦ (p : ℝ) < D.x₁ ∧ legendreSym P.d p ≠ 1) := by
    ext p
    simp only [mem_map, mem_smallNonsplitPrimes, mem_filter, Nat.mem_primesLE, Nat.cast_lt]
    constructor
    · rintro ⟨q, ⟨hlt, hleg⟩, rfl⟩
      exact ⟨⟨hlt.le.trans hcut, q.property⟩, hlt, hleg⟩
    · rintro ⟨⟨_, hp⟩, hlt, hleg⟩
      exact ⟨⟨p, hp⟩, ⟨hlt, hleg⟩, rfl⟩
  have hsum : (∑ p ∈ (smallNonsplitPrimes P.d D.x₁).map e, gain p * log (p : ℝ)) =
      ∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p.val : ℝ) :=
    sum_subtype_map_embedding fun p _ ↦ congrArg (· * log (p.val : ℝ)) (D.primeGain_def p).symm
  rw [← hsum, hset]
  simpa only [gain, P.placePrimeSum_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    two_mul_sum_smallNonsplit_chainPrimeGain_mul_log P.d (A := x * D.b) (m := 2 ^ D.e)
      (k := 3 ^ D.e' + 1 - 2 ^ D.e) (S := A) (next := fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ)
      (Nat.cast_pos.mpr D.x₁_pos) (by positivity) hlo hhi

/-- The level prime covers the excess of the long jet over the expected prime sum, for all
lifts, up to `32 * (x * b) * log b`. -/
theorem mul_jetSize_sub_mainPrimeSum_sub_le :
    let c := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))
    (2 : ℝ) ^ D.e * (jetSize c (x * D.b) - D.mainPrimeSum) -
      (x * D.b : ℕ) * log D.N ≤ 32 * (x * D.b : ℕ) * log D.b := by
  intro c
  let E := P.hostField (22 * D.e)
  let M := (D.p₀ : ℝ) * D.p₁
  let B := log (M * rootDiscr E / (2 * π))
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.prime_p₀.pos) (Nat.cast_pos.mpr D.prime_p₁.pos)
  have hrd : 0 < rootDiscr E := zero_lt_one.trans_le (TauCeti.NumberField.one_le_rootDiscr E)
  have hc : c = B - P.jetLogCorrection := by
    dsimp only [c, B]
    rw [log_div hM.ne' (P.jetScale_pos E).ne', P.log_jetScale,
      log_div (mul_pos hM hrd).ne' (by positivity), log_mul hM.ne' hrd.ne']
    ring
  have hd : P.d ≠ 2 := fun h ↦ by simpa [h] using P.d_mod_eight
  have hconst : (logDerivMean P.d 1 1).re = -1 - P.jetLogCorrection := by
    rw [logDerivMean_modOne_at_one P.d hd, jacobiChar_eq_ringHomComp_quadraticChar,
      P.jetLogCorrection_def]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    ring
  have hMhi : M ≤ (D.b : ℝ) ^ 22 := by
    simpa only [← pow_add] using mul_le_mul
      (by exact_mod_cast D.p₀_mem.2 : (D.p₀ : ℝ) ≤ (D.b : ℝ) ^ 11)
      (by exact_mod_cast D.p₁_mem.2 : (D.p₁ : ℝ) ≤ (D.b : ℝ) ^ 11)
      (Nat.cast_nonneg _) (by positivity)
  have hB : B ≤ 23 * log D.b := calc
    B ≤ log ((D.b : ℝ) ^ 23) := by
      refine log_le_log (by positivity : 0 < M * rootDiscr E / (2 * π)) ?_
      calc
        _ ≤ M * rootDiscr E := div_le_self (by positivity) (by linarith [Real.two_le_pi])
        _ ≤ (D.b : ℝ) ^ 22 * D.b :=
          mul_le_mul hMhi D.rootDiscr_hostField_le hrd.le (by positivity)
        _ = _ := (pow_succ _ _).symm
    _ = _ := by rw [log_pow]; norm_num
  have hxb : x ≤ D.b := ((Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁).trans
    ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b)
  have ha : log (x * D.b : ℕ) ≤ 2 * log D.b := by
    rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr D.x_pos.ne') (Nat.cast_ne_zero.mpr D.b_pos.ne')]
    linarith only [log_le_log (Nat.cast_pos.mpr D.x_pos) (Nat.cast_le.mpr hxb)]
  have hN := D.log_N_mem.1
  rw [ThetaLift.logLevelMin_def] at hN
  rw [jetSize_def, hc, D.mainPrimeSum_def, hconst]
  -- The same constant occurs in the jet scale and in the prime sum.
  rw [show B - P.jetLogCorrection = B + 1 + (-1 - P.jetLogCorrection) by ring]
  have hm := D.chainLength_le_cutoff.trans (Nat.le_mul_of_pos_right x D.b_pos)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    OneSidedBound.mul_jetSize_sub_mainPrimeSum_sub_le hm
      (by linarith [D.sixty_four_le_log_b]) ha hB hN

/-- Subtracting the level cost from the chain's reference jet cost leaves at most the
main direction amount minus the weighted remainder, plus twice the log-weighted gain
and the error `32 * f * (x * b) * log b`, where `f` is the number of place labels.
The direction amount is written explicitly as the sum of the jet costs less the capped
prime sums at the direction-row weights, scaled by the number of rows and lifts. -/
theorem chainSize_sub_le :
    let s := 22 * D.e
    let A := univ.filter fun τ : (ZMod (P.q₁ s))ˣ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1
    let κ : (ZMod (P.q₁ s))ˣ → ℕ := fun τ ↦ if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁
    let c := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField s))
    let a := x * D.b
    let m := (2 : ℝ) ^ D.e
    let k := ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ)
    m * (A.card * jetSize c a + k * ∑ τ, jetSize c (κ τ)) - A.card * a * log D.N ≤
      m * k * (∑ τ, (jetSize c (κ τ) - P.placePrimeSum s a (fun u ↦ κ u) (κ τ) τ)) -
        m * P.totalRemainder s D.bPlaces a a x D.x₁ +
        2 * (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p.val : ℝ)) +
        32 * Fintype.card (ZMod (P.q₁ s))ˣ * a * log D.b := by
  intro s A κ c a m k
  have hrem : P.totalRemainder s D.bPlaces a a x D.x₁ =
      (∑ τ ∈ A, P.placePrimeSum s a (fun u ↦ κ u) a τ) - A.card * D.mainPrimeSum := by
    have hw : (fun τ ↦ (κ τ : ℝ)) =
        (fun τ ↦ if τ ∈ D.bPlaces then (a : ℝ) / x else (a : ℝ) / D.x₁) := by
      funext τ
      simpa only [a, Nat.cast_mul] using D.weight_cast_eq τ
    rw [P.totalRemainder_def, ← hw, D.mainPrimeSum_def, sum_sub_distrib, sum_const, nsmul_eq_mul,
      Fintype.expect_eq_sum_div_card]
  have hexcess := mul_le_mul_of_nonneg_left D.mul_jetSize_sub_mainPrimeSum_sub_le
    (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
  have hcard : (A.card : ℝ) ≤ Fintype.card (ZMod (P.q₁ s))ˣ := by
    exact_mod_cast A.card_le_univ
  have hscale : 0 ≤ 32 * (a : ℝ) * log D.b := by positivity
  have herr := mul_le_mul_of_nonneg_right hcard hscale
  rw [D.two_mul_sum_primeGain_mul_log, hrem, sum_sub_distrib]
  -- The prime sums cancel algebraically; only the level-window excess needs an estimate.
  dsimp only [s, A, κ, c, a, m, k] at hexcess herr ⊢
  linarith only [hexcess, herr]

end TauCeti.OneSidedBound.AdmissibleData
