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
public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetExcess
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ModOne
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowSizes
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# Archimedean cost of the theta-lift diagrams

The cost is the sum of the logarithmic derivative sizes over the rows at each step
and place. After subtracting the level contribution on the long rows, the remaining
cost is controlled by the signed prime remainder and the small nonsplit gains. This
is the exponent comparison needed to bound the norm of the restricted chain.

The comparison is that of `New.Data.chainSize_sub_le` in
[lsernau/grh-lean, `New/UpperBound/Size/ArchimedeanSize.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public noncomputable section

open Finset NumberField Real
open Set (Icc)
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The cyclotomic places of base class one, which carry the long rows. -/
def aPlaces : Finset (ZMod (P.q₁ (22 * D.e)))ˣ :=
  univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1

/-- A cyclotomic place carries a long row exactly when its base class is one. -/
@[simp] theorem mem_aPlaces {τ : (ZMod (P.q₁ (22 * D.e)))ˣ} :
    τ ∈ D.aPlaces ↔ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 := by
  simp [aPlaces]

/-- The direction order is `b` on the sparse set and `x b / x₁` elsewhere. -/
def cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁

/-- The two values of the direction order in its natural-number coordinates. -/
theorem cutoffWeight_def (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.cutoffWeight τ = if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ := (rfl)

/-- The two values of the direction order in real coordinates. -/
theorem cast_cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (D.cutoffWeight τ : ℝ) = if τ ∈ D.bPlaces then (x : ℝ) * D.b / x else (x : ℝ) * D.b / D.x₁ := by
  have hdvd := ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).mul_left x
  by_cases h : τ ∈ D.bPlaces
  · simp [cutoffWeight, h, (Nat.cast_ne_zero.mpr D.x_pos.ne' : (x : ℝ) ≠ 0)]
  · simp [cutoffWeight, h, Nat.cast_div_charZero hdvd]

/-- The logarithmic coefficient in the size of jets on the admissible host. -/
def jetLogScale : ℝ := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))

/-- The logarithmic coefficient is the logarithm of the ratio of principal level to host scale. -/
theorem jetLogScale_def :
    D.jetLogScale = log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e))) := (rfl)

/-- The main amount is the total direction cost with the place prime sums subtracted,
repeated for all directions and all lifts. -/
def mainAmount : ℝ :=
  let s := 22 * D.e
  let k := (3 : ℕ) ^ D.e' + 1 - 2 ^ D.e
  (2 : ℝ) ^ D.e * k * directionAmount univ D.cutoffWeight D.jetLogScale
    (fun τ ↦ P.placePrimeSum s (x * D.b) (fun σ ↦ D.cutoffWeight σ) (D.cutoffWeight τ) τ)

/-- Expand the main amount in terms of the direction jet costs and capped prime sums. -/
theorem mainAmount_def :
    D.mainAmount = (2 : ℝ) ^ D.e * ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e : ℕ) *
      directionAmount univ D.cutoffWeight D.jetLogScale
        (fun τ ↦ P.placePrimeSum (22 * D.e) (x * D.b) (fun σ ↦ D.cutoffWeight σ)
          (D.cutoffWeight τ) τ) := (rfl)

/-- The logarithmic jet cost of the rows of the definite lift diagrams, summed over
all steps and cyclotomic places. -/
def chainJetCost : ℝ :=
  let r := (3 : ℕ) ^ D.e'
  let k := r + 1 - 2 ^ D.e
  ∑ j ∈ range (2 ^ D.e), ∑ τ : (ZMod (P.q₁ (22 * D.e)))ˣ, ∑ i ∈ range (k + j * (5 * r + 1)),
    jetSize D.jetLogScale
      ((ThetaLift.liftDiagram k (5 * r + 1) j (if τ ∈ D.aPlaces then x * D.b else 0)
        (D.cutoffWeight τ) (r ^ 8)).rowLen i)

/-- Read the chain cost as the sum of the individual row costs. -/
theorem chainJetCost_def :
    let r := (3 : ℕ) ^ D.e'
    let k := r + 1 - 2 ^ D.e
    D.chainJetCost =
      ∑ j ∈ range (2 ^ D.e), ∑ τ : (ZMod (P.q₁ (22 * D.e)))ˣ, ∑ i ∈ range (k + j * (5 * r + 1)),
        jetSize D.jetLogScale
          ((ThetaLift.liftDiagram k (5 * r + 1) j (if τ ∈ D.aPlaces then x * D.b else 0)
            (D.cutoffWeight τ) (r ^ 8)).rowLen i) := (rfl)

/-- The product of the auxiliary primes is in the principal-level size interval. -/
theorem principalLevel_mem_Icc :
    (D.p₀ : ℝ) * D.p₁ ∈ Icc ((D.b : ℝ) ^ 20) ((D.b : ℝ) ^ 22) := by
  have hlo := Nat.mul_le_mul D.p₀_mem.1 D.p₁_mem.1
  have hhi := Nat.mul_le_mul D.p₀_mem.2 D.p₁_mem.2
  rw [← pow_add] at hlo hhi
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- The coefficient of the jet order lies between `20 log b` and `23 log b`. -/
theorem jetLogScale_mem_Icc : D.jetLogScale ∈ Icc (20 * log (D.b : ℝ)) (23 * log (D.b : ℝ)) := by
  have hsq₁ := pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2
  have hsq₂ := pow_le_pow_left₀ (by positivity) D.length_mem.2 2
  rw [sq_sqrt (Nat.cast_nonneg x)] at hsq₁
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)] at hsq₂
  have hdyadic := pow_le_pow_left₀ (by positivity) hsq₂ 11
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hdyadic
  have hxb : x ^ 13 ≤ D.b := (pow_le_pow_right₀ D.x_pos (by decide)).trans
    (D.pow_x_le_x₁.trans ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b))
  rw [D.jetLogScale_def]
  exact P.log_M_div_jetScale_hostField_mem_Icc (m := 2 ^ D.e) (s := 22 * D.e) D.constant_le
    D.log_b_pow_le (by exact_mod_cast hsq₁) (by rw [← pow_mul, mul_comm D.e])
    (by simpa only [Nat.reduceMul, mul_comm D.e 22] using hdyadic) hxb D.principalLevel_mem_Icc

/-- The long-row size less its expected prime sum, after the level payment, costs at
most `32 a log b` for the whole chain at one long place. -/
theorem longRow_excess_le :
    let a := x * D.b
    let w := 𝔼 τ : (ZMod (P.q₁ (22 * D.e)))ˣ, log (D.cutoffWeight τ)
    let expected := (a : ℝ) * (log a - w + (logDerivMean P.d 1 1).re)
    (2 : ℝ) ^ D.e * (jetSize D.jetLogScale a - expected) - a * log (D.N : ℝ) ≤
      32 * a * log (D.b : ℝ) := by
  intro a w expected
  let E := P.hostField (22 * D.e)
  let M := (D.p₀ : ℝ) * D.p₁
  let B := log (M * rootDiscr E / (2 * π))
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.prime_p₀.pos) (Nat.cast_pos.mpr D.prime_p₁.pos)
  have hrd : 0 < rootDiscr E := zero_lt_one.trans_le (TauCeti.NumberField.one_le_rootDiscr E)
  have hd : P.d ≠ 2 := fun he ↦ by simpa [he] using P.d_mod_eight
  have hc : (logDerivMean P.d 1 1).re = -P.jetLogCorrection - 1 := by
    rw [logDerivMean_modOne_at_one P.d hd, P.jetLogCorrection_def,
      jacobiChar_eq_ringHomComp_quadraticChar, Complex.sub_re, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re]
    ring
  have hC : D.jetLogScale = B + 1 + (logDerivMean P.d 1 1).re := by
    rw [D.jetLogScale_def, log_div hM.ne' (P.jetScale_pos E).ne', P.log_jetScale, hc]
    simp only [B, log_div (mul_ne_zero hM.ne' hrd.ne') (by positivity : 2 * π ≠ 0),
      log_mul hM.ne' hrd.ne']
    ring
  have hB : B ≤ 23 * log (D.b : ℝ) := by
    have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
    calc
      _ ≤ log ((D.b : ℝ) ^ 23) := by
        apply log_le_log (by positivity : 0 < M * rootDiscr E / (2 * π))
        calc
          _ ≤ M * rootDiscr E := div_le_self (by positivity) (by linarith [Real.two_le_pi])
          _ ≤ (D.b : ℝ) ^ 22 * D.b :=
            mul_le_mul D.principalLevel_mem_Icc.2 D.rootDiscr_hostField_le hrd.le (by positivity)
          _ = _ := by ring
      _ = _ := by rw [Real.log_pow]; norm_num
  have hxb : x ≤ D.b := ((Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁).trans
    ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b)
  have ha : log (a : ℝ) ≤ 2 * log (D.b : ℝ) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow]
    exact log_le_log (Nat.cast_pos.mpr (Nat.mul_pos D.x_pos D.b_pos))
      (by exact_mod_cast (show a ≤ D.b ^ 2 by simpa [a, sq] using Nat.mul_le_mul_right D.b hxb))
  rw [jetSize_def, hC]
  have hN := D.log_N_mem.1
  rw [ThetaLift.logLevelMin_def] at hN
  push_cast at hN
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    mul_jetSize_sub_mainPrimeSum_sub_le (a := a) (m := 2 ^ D.e) (A := w) (B := B)
      (c := (logDerivMean P.d 1 1).re) (logN := log (D.N : ℝ))
      (D.chainLength_le_cutoff.trans (Nat.le_mul_of_pos_right _ D.b_pos))
      (by linarith [D.sixty_four_le_log_b]) ha hB (by
        simpa only [w, B, M, E, cutoffWeight, Nat.cast_pow, Nat.cast_ofNat, apply_ite] using hN)

/-- The actual diagram cost exceeds the reference row cost by at most half the error unit. -/
theorem chainJetCost_le :
    let r := (3 : ℕ) ^ D.e'
    let k := r + 1 - 2 ^ D.e
    D.chainJetCost ≤ (2 : ℝ) ^ D.e * (D.aPlaces.card * jetSize D.jetLogScale (x * D.b) +
      k * ∑ τ, jetSize D.jetLogScale (D.cutoffWeight τ)) +
      Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * (x * D.b : ℕ) * log (D.b : ℝ) ^ 3 / 2 := by
  intro r k
  let n (j : ℕ) := k + j * (5 * r + 1)
  let row (j : ℕ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) (i : ℕ) :=
    (ThetaLift.liftDiagram k (5 * r + 1) j (if τ ∈ D.aPlaces then x * D.b else 0)
      (D.cutoffWeight τ) (r ^ 8)).rowLen i
  have hxx₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hxb := hxx₁.trans ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b)
  have hscale := D.jetLogScale_mem_Icc
  have hrow (j : ℕ) (hj : j < (2 : ℕ) ^ D.e) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) (i : ℕ) :=
    D.rowLen_liftDiagram_le_row_budget τ hj.le i
  rw [D.chainJetCost_def]
  simpa only [n, row, jetSize_def, Nat.cast_pow, Nat.cast_ofNat] using
    D.aPlaces.sum_row_size_sum_le D.cutoffWeight n row D.chainLength_le_cutoff hxx₁ hxb
      (by linarith [D.sixty_four_le_log_b])
      (by linarith [hscale.1, log_natCast_nonneg D.b]) hscale.2
      (fun j hj ↦ D.definiteRank_mul_halfGap_sq_le (j := j) hj.le)
      (fun j hj τ i _ ↦ by simpa only [row, mem_aPlaces, cutoffWeight] using
        (hrow j hj τ i).1.trans (hrow j hj τ i).2)
      (fun j hj τ i _ ↦ by simpa only [row, mem_aPlaces, cutoffWeight] using (hrow j hj τ i).1)

/-- The weighted sum of the actual small nonsplit gains restores the long-row and direction
prime sums. -/
theorem two_mul_sum_primeGain_mul_log :
    let s := 22 * D.e
    let k := (3 : ℕ) ^ D.e' + 1 - 2 ^ D.e
    let S := P.placePrimeSum s (x * D.b) (fun τ ↦ (D.cutoffWeight τ : ℝ))
    2 * (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p.val : ℝ)) =
      (2 : ℝ) ^ D.e * ((∑ τ ∈ D.aPlaces, S ((x : ℝ) * D.b) τ) +
        k * ∑ τ, S (D.cutoffWeight τ) τ) := by
  intro s k S
  let g (p : ℕ) := chainPrimeGain P.d (x * D.b) (2 ^ D.e) k D.aPlaces ((x : ℝ) * D.b)
    (fun τ ↦ D.cutoffWeight τ) (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ) p
  have hxx₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hcut : D.x₁ ≤ x * D.b := ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b).trans
    (Nat.le_mul_of_pos_left _ D.x_pos)
  have hfin : (Nat.primesLE (x * D.b)).filter
      (fun p : ℕ ↦ (p : ℝ) < D.x₁ ∧ legendreSym P.d p ≠ 1) =
      (Nat.primesBelow D.x₁).filter (fun p : ℕ ↦ legendreSym P.d p ≠ 1) := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primesBelow, Nat.cast_lt]
    constructor
    · exact fun ⟨⟨_, hp⟩, hlt, hχ⟩ ↦ ⟨⟨hlt, hp⟩, hχ⟩
    · exact fun ⟨⟨hlt, hp⟩, hχ⟩ ↦ ⟨⟨hlt.le.trans hcut, hp⟩, hlt, hχ⟩
  have hκ (τ : (ZMod (P.q₁ s))ˣ) :
      (x : ℝ) * D.b / D.x₁ ≤ D.cutoffWeight τ ∧ (D.cutoffWeight τ : ℝ) ≤ (x : ℝ) * D.b := by
    have h := (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces) hxx₁ D.order_mul_dvd_b).2
    rw [← D.cutoffWeight_def] at h
    have hdvd := ((dvd_mul_left D.x₁ (P.q₁ s)).trans D.order_mul_dvd_b).mul_left x
    have hlo : ((x * D.b / D.x₁ : ℕ) : ℝ) ≤ D.cutoffWeight τ := Nat.cast_le.mpr h.1
    rw [Nat.cast_div_charZero hdvd, Nat.cast_mul] at hlo
    exact ⟨hlo, by exact_mod_cast h.2.trans (Nat.le_mul_of_pos_left _ D.x_pos)⟩
  have heq := two_mul_sum_smallNonsplit_chainPrimeGain_mul_log P.d
    (A := x * D.b) (m := 2 ^ D.e) (k := k) (S := D.aPlaces) (a := (x : ℝ) * D.b)
    (κ := fun τ ↦ D.cutoffWeight τ) (next := fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ)
    (Nat.cast_pos.mpr D.x₁_pos) (by positivity) (fun τ ↦ (hκ τ).1) (fun τ ↦ (hκ τ).2)
  rw [hfin] at heq
  have hsub : (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p.val : ℝ)) =
      ∑ p ∈ (Nat.primesBelow D.x₁).filter (fun p : ℕ ↦ legendreSym P.d p ≠ 1),
        g p * log (p : ℝ) := by
    refine sum_bij (fun p _ ↦ p.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
    · intro p hp
      obtain ⟨hlt, hχ⟩ := mem_smallNonsplitPrimes.mp hp
      exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hlt, p.property⟩, hχ⟩
    · intro p hp
      obtain ⟨hp, hχ⟩ := mem_filter.mp hp
      obtain ⟨hlt, hprime⟩ := Nat.mem_primesBelow.mp hp
      exact ⟨⟨p, hprime⟩, mem_smallNonsplitPrimes.mpr ⟨hlt, hχ⟩, rfl⟩
    · intro p _
      simp only [g, D.primeGain_def, aPlaces, cutoffWeight, s, k]
  rw [hsub]
  simpa only [S, g, P.placePrimeSum_def, Nat.cast_pow, Nat.cast_ofNat] using heq

/-- After the level payment on the long rows, the actual chain cost is bounded by the main
amount less the weighted remainder, with the log-weighted prime gains restored and at most
one error unit. All lengths, caps, gains, and the level are those of the same datum. -/
theorem chainSize_sub_le :
    D.chainJetCost - D.aPlaces.card * (x * D.b : ℕ) * log (D.N : ℝ) ≤
      D.mainAmount - (2 : ℝ) ^ D.e *
        P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ +
      2 * (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p.val : ℝ)) +
      Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * (x * D.b : ℕ) * log (D.b : ℝ) ^ 3 := by
  let a := x * D.b
  let f := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
  let expected := (a : ℝ) * (log a - (𝔼 τ, log (D.cutoffWeight τ)) + (logDerivMean P.d 1 1).re)
  let S := P.placePrimeSum (22 * D.e) a (fun τ ↦ (D.cutoffWeight τ : ℝ))
  have hrem : P.totalRemainder (22 * D.e) D.bPlaces a ((x : ℝ) * D.b) x D.x₁ =
      (∑ τ ∈ D.aPlaces, S a τ) - D.aPlaces.card * expected := by
    simp only [P.totalRemainder_def, aPlaces, S, expected, Fintype.expect_eq_sum_div_card,
      D.cast_cutoffWeight, Nat.cast_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, a]
  have hA : D.aPlaces.card ≤ f := (card_le_card (subset_univ _)).trans_eq card_univ
  have hL := D.sixty_four_le_log_b
  have herr : (D.aPlaces.card : ℝ) * (32 * a * log (D.b : ℝ)) ≤
      f * a * log (D.b : ℝ) ^ 3 / 2 := by
    have hL' : 32 * log (D.b : ℝ) ≤ log (D.b : ℝ) ^ 3 / 2 := by
      have hsq : 64 ≤ log (D.b : ℝ) ^ 2 := by
        nlinarith only [hL, sq_nonneg (log (D.b : ℝ) - 8)]
      nlinarith only [mul_le_mul_of_nonneg_right hsq (log_natCast_nonneg D.b)]
    calc
      _ = (D.aPlaces.card : ℝ) * a * (32 * log (D.b : ℝ)) := by ring
      _ ≤ f * a * (log (D.b : ℝ) ^ 3 / 2) := by gcongr
      _ = _ := by ring
  have hrow := mul_le_mul_of_nonneg_left D.longRow_excess_le (Nat.cast_nonneg D.aPlaces.card)
  have hchain := D.chainJetCost_le
  have hgain := D.two_mul_sum_primeGain_mul_log
  rw [hrem, D.mainAmount_def, directionAmount_def, sum_sub_distrib]
  dsimp only [a, f, expected, S] at hchain hgain hrow herr ⊢
  simp only [Nat.cast_mul] at hchain hrow herr ⊢
  -- The direction sums cancel the corresponding gains, and the long sum leaves its main term.
  linarith only [hchain, hgain, hrow, herr]

end TauCeti.OneSidedBound.AdmissibleData
