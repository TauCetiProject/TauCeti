/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ChainPrimeGain
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder
public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetExcess
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ModOne
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowSizes
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# The level-corrected cost of the rows of a theta-lift chain

The row allowances bound the total logarithmic jet cost of the lift diagrams. The contribution
of the level prime pays for the excess of the long rows over the expected prime sums. The
remaining reference costs can then be written using the main amount, the total remainder, and
the log-weighted local prime gains. This is the exponent needed in bounding the sizes of the
composite-lift kernels.

The estimate corresponds to `New.Data.chainSize_sub_le` in [lsernau/grh-lean,
`New/UpperBound/Size/ArchimedeanSize.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open Finset NumberField Real
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The logarithmic cost of the rows of the lift diagram of step `j`, summed over the
cyclotomic places. The logarithmic scale is `log(M/Ω)` from the two auxiliary primes and
the archimedean scale of the host field. -/
noncomputable def liftRowCost (j : ℕ) : ℝ :=
  let r := (3 : ℕ) ^ D.e'
  let k := r + 1 - 2 ^ D.e
  let t := 5 * r + 1
  let c := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))
  ∑ τ, ∑ i ∈ range (k + j * t), jetSize c
    ((ThetaLift.liftDiagram k t j (if τ ∈ D.aPlaces then x * D.b else 0)
      (D.cutoffWeight τ) (r ^ 8)).rowLen i)

/-- Read the logarithmic cost of a lift as a sum of jet sizes over the rows of its diagrams. -/
theorem liftRowCost_def (j : ℕ) :
    let r := (3 : ℕ) ^ D.e'
    let k := r + 1 - 2 ^ D.e
    let t := 5 * r + 1
    let c := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))
    D.liftRowCost j = ∑ τ, ∑ i ∈ range (k + j * t), jetSize c
      ((ThetaLift.liftDiagram k t j (if τ ∈ D.aPlaces then x * D.b else 0)
        (D.cutoffWeight τ) (r ^ 8)).rowLen i) := (rfl)

-- Multiplying the two auxiliary prime windows gives the window for their product.
private theorem auxiliaryLevel_mem_Icc :
    (D.p₀ : ℝ) * D.p₁ ∈ Set.Icc ((D.b : ℝ) ^ 20) ((D.b : ℝ) ^ 22) := by
  constructor
  · rw [show (20 : ℕ) = 10 + 10 by decide, pow_add]
    exact_mod_cast Nat.mul_le_mul D.p₀_mem.1 D.p₁_mem.1
  · rw [show (22 : ℕ) = 11 + 11 by decide, pow_add]
    exact_mod_cast Nat.mul_le_mul D.p₀_mem.2 D.p₁_mem.2

/-- On admissible data the logarithmic jet scale `log(M/Ω)` lies between `20 log b` and
`23 log b`, where `M` is the product of the two auxiliary primes. -/
theorem log_auxiliaryLevel_div_jetScale_mem_Icc :
    log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e))) ∈
      Set.Icc (20 * log (D.b : ℝ)) (23 * log (D.b : ℝ)) := by
  have hm := pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2
  rw [sq_sqrt (Nat.cast_nonneg x)] at hm
  have hdyadic := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ D.e) D.length_mem.2 22
  have hsqrt : √(x : ℝ) ^ 22 = (x : ℝ) ^ 11 := by
    rw [show 22 = 2 * 11 by decide, pow_mul, sq_sqrt (Nat.cast_nonneg x)]
  rw [mul_pow, ← pow_mul', hsqrt] at hdyadic
  have hxb : x ^ 13 ≤ D.b := calc
    _ ≤ x ^ (10 ^ 6) := pow_le_pow_right₀ D.x_pos (by decide)
    _ ≤ D.x₁ := D.pow_x_le_x₁
    _ ≤ D.x₁ ^ (10 ^ 6) := Nat.le_self_pow (by decide) _
    _ ≤ D.b := D.pow_x₁_le_b
  exact P.log_M_div_jetScale_hostField_mem_Icc D.constant_le D.log_b_pow_le
    (m := 2 ^ D.e) (by exact_mod_cast hm) (by rw [← pow_mul']) hdyadic hxb D.auxiliaryLevel_mem_Icc

/-- The sum of the row costs of the lifts is bounded by the reference cost of the long
rows and direction rows, plus half the error unit `f * a * (log b)^3`. -/
theorem sum_liftRowCost_le :
    let m := (2 : ℕ) ^ D.e
    let k := (3 : ℕ) ^ D.e' + 1 - m
    let c := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))
    let a := x * D.b
    let f := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
    ∑ j ∈ range m, D.liftRowCost j ≤
      m * (D.aPlaces.card * jetSize c a + k * ∑ τ, jetSize c (D.cutoffWeight τ)) +
        (f : ℝ) * (a : ℝ) * log (D.b : ℝ) ^ 3 / 2 := by
  intro m k c a f
  have hx₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hxb := hx₁.trans ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b)
  have hc := D.log_auxiliaryLevel_div_jetScale_mem_Icc
  have hrow (j : ℕ) (hj : j < m) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) (i : ℕ) :=
    D.rowLen_liftDiagram_le_row_budget τ hj.le i
  simp only [liftRowCost_def, jetSize_def]
  refine Finset.sum_row_size_sum_le D.aPlaces D.cutoffWeight _ _ D.chainLength_le_cutoff hx₁ hxb
    ((by norm_num : (13 : ℝ) ≤ 64).trans D.sixty_four_le_log_b)
    ((by positivity : 0 ≤ 20 * log (D.b : ℝ)).trans hc.1) hc.2
    (fun j hj ↦ D.definiteRank_mul_halfGap_sq_le hj.le) ?_ ?_
  · intro j hj τ i _
    simpa only [mem_aPlaces, cutoffWeight_def] using (hrow j hj τ i).1.trans (hrow j hj τ i).2
  · intro j hj τ i _
    simpa only [mem_aPlaces, cutoffWeight_def] using (hrow j hj τ i).1

/-- The host root discriminant is at most `b`: the cyclotomic order times the second cutoff
already divides `b`, and the second cutoff dominates the quadratic discriminant. -/
theorem rootDiscr_hostField_le_large_cutoff :
    rootDiscr (P.hostField (22 * D.e)) ≤ (D.b : ℝ) := by
  have hd : (P.d : ℝ) ≤ log (D.b : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (P.max_le_constantBound vacuumBound))).trans
      (P.constantBound_le_log vacuumBound D.constant_le)
  have hlogx : log (D.b : ℝ) ≤ x := by
    calc
      _ = log (D.b : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith [D.sixty_four_le_log_b]) (by decide)
      _ ≤ x := D.log_b_pow_le
  have hx₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hd' : (P.d : ℝ) ≤ D.x₁ := hd.trans (hlogx.trans (Nat.cast_le.mpr hx₁))
  have hq := (P.rootDiscr_mem_Icc (22 * D.e) (P.hostField (22 * D.e)) P.discr_baseField).2
  refine hq.trans ((mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _)).trans ?_)
  exact_mod_cast Nat.le_of_dvd D.b_pos D.order_mul_dvd_b

-- The expected prime sum uses the same quadratic logarithmic derivative as `jetScale`.
private theorem long_row_excess_le :
    let m := (2 : ℕ) ^ D.e
    let a := x * D.b
    let c := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))
    let μ := 𝔼 τ, log (D.cutoffWeight τ : ℝ)
    let expected := (a : ℝ) * (log a - μ + (logDerivMean P.d 1 1).re)
    m * (jetSize c a - expected) - a * log (D.N : ℝ) ≤ 32 * a * log (D.b : ℝ) := by
  intro m a c μ expected
  let M : ℝ := (D.p₀ : ℝ) * D.p₁
  let rd := rootDiscr (P.hostField (22 * D.e))
  let B := log (M * rd / (2 * π))
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.prime_p₀.pos) (Nat.cast_pos.mpr D.prime_p₁.pos)
  have hrd : 0 < rd := zero_lt_one.trans_le (TauCeti.NumberField.one_le_rootDiscr _)
  have hπ : 0 < 2 * π := by positivity
  have hd : P.d ≠ 2 := fun h ↦ by simpa [h] using P.d_mod_eight
  have hconst : (logDerivMean P.d 1 1).re = -P.jetLogCorrection - 1 := by
    rw [logDerivMean_modOne_at_one _ hd, P.jetLogCorrection_def,
      jacobiChar_eq_ringHomComp_quadraticChar]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    ring
  have hc : c = B + 1 + (logDerivMean P.d 1 1).re := by
    simp only [c, B, log_div hM.ne' (P.jetScale_pos _).ne', P.log_jetScale, M, rd,
      log_div (mul_ne_zero hM.ne' hrd.ne') hπ.ne', log_mul hM.ne' hrd.ne', hconst]
    ring
  have hB : B ≤ 23 * log (D.b : ℝ) := by
    calc
      _ ≤ log ((D.b : ℝ) ^ 22 * D.b) := by
        apply log_le_log (by positivity : 0 < M * rd / (2 * π))
        exact (div_le_self (by positivity) (by linarith [pi_gt_three])).trans
          (mul_le_mul D.auxiliaryLevel_mem_Icc.2 D.rootDiscr_hostField_le_large_cutoff
            hrd.le (by positivity))
      _ = _ := by rw [← pow_succ, log_pow]; norm_num
  have hx₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hxb := hx₁.trans ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b)
  have ha : log (a : ℝ) ≤ 2 * log (D.b : ℝ) := by
    rw [show (a : ℝ) = (x : ℝ) * D.b from Nat.cast_mul x D.b,
      log_mul (Nat.cast_ne_zero.mpr D.x_pos.ne') (Nat.cast_ne_zero.mpr D.b_pos.ne')]
    linarith only [log_le_log (Nat.cast_pos.mpr D.x_pos) (Nat.cast_le.mpr hxb)]
  have hN : (m : ℝ) * μ + ((m : ℝ) - 1) * B - 15 / 2 * log (D.b : ℝ) ≤ log (D.N : ℝ) := by
    simpa only [ThetaLift.logLevelMin_def, μ, cutoffWeight_def, B, M, rd, m] using D.log_N_mem.1
  rw [jetSize_def, hc]
  exact mul_jetSize_sub_mainPrimeSum_sub_le
    (D.chainLength_le_cutoff.trans (Nat.le_mul_of_pos_right _ D.b_pos))
    ((by norm_num : (2 : ℝ) ≤ 64).trans D.sixty_four_le_log_b) ha hB hN

/-- Subtracting the level contribution from the total row cost leaves at most the main
amount minus the weighted total remainder plus the doubled log-weighted prime gains and
the explicit row error. The gain sum needs only nonsplit primes below `x₁`. -/
theorem chain_row_cost_sub_level_le :
    let s := 22 * D.e
    let m := (2 : ℕ) ^ D.e
    let k := (3 : ℕ) ^ D.e' + 1 - m
    let a := x * D.b
    let f := Fintype.card (ZMod (P.q₁ s))ˣ
    let c := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField s))
    let κ := fun τ ↦ (D.cutoffWeight τ : ℝ)
    let main := (m : ℝ) * k * directionAmount univ D.cutoffWeight c (fun τ ↦
      P.placePrimeSum s a κ (κ τ) τ)
    let gain := chainPrimeGain P.d a m k D.aPlaces (a : ℝ) κ
      (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ)
    (∑ j ∈ range m, D.liftRowCost j) - D.aPlaces.card * (a : ℝ) * log (D.N : ℝ) ≤
      main - m * P.totalRemainder s D.bPlaces a a x D.x₁ +
        2 * (∑ p ∈ (Nat.primesLE a).filter (fun p ↦ p < D.x₁ ∧ legendreSym P.d p ≠ 1),
          gain p * log p) + (f : ℝ) * (a : ℝ) * log (D.b : ℝ) ^ 3 / 2 +
        32 * (f : ℝ) * (a : ℝ) * log (D.b : ℝ) := by
  intro s m k a f c κ main gain
  let expected := (a : ℝ) * (log a - (𝔼 τ, log (κ τ)) + (logDerivMean P.d 1 1).re)
  have hx₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hκ (τ) : a / (D.x₁ : ℝ) ≤ κ τ ∧ κ τ ≤ a := by
    dsimp only [κ]
    constructor
    · rw [D.cast_cutoffWeight]
      split_ifs
      · simpa only [a, Nat.cast_mul] using div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) a)
          (Nat.cast_pos.mpr D.x_pos) (Nat.cast_le.mpr hx₁)
      · simp only [a, Nat.cast_mul, le_refl]
    · rw [D.cutoffWeight_def]
      have h := (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces) hx₁ D.order_mul_dvd_b).2.2
      exact Nat.cast_le.mpr (h.trans (Nat.le_mul_of_pos_left _ D.x_pos))
  have hrem : P.totalRemainder s D.bPlaces a a x D.x₁ =
      ∑ τ ∈ D.aPlaces, (P.placePrimeSum s a κ a τ - expected) := by
    simp only [Parameters.totalRemainder_def, aPlaces_def, s, expected,
      Fintype.expect_eq_sum_div_card, κ, D.cast_cutoffWeight, a, Nat.cast_mul]
  have hcancel := mul_sum_sub_sub_add_two_mul_sum_chainPrimeGain_eq P.d
    (A := a) (m := m) (k := k) (S := D.aPlaces) (next := fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ)
    (Nat.cast_pos.mpr D.x₁_pos) (Nat.cast_nonneg a) (fun τ ↦ (hκ τ).1) (fun τ ↦ (hκ τ).2)
    (fun τ ↦ jetSize c (D.cutoffWeight τ)) expected
  have hcancel' : main - m * P.totalRemainder s D.bPlaces a a x D.x₁ +
      2 * (∑ p ∈ (Nat.primesLE a).filter (fun p ↦ p < D.x₁ ∧ legendreSym P.d p ≠ 1),
        gain p * log p) = m * D.aPlaces.card * expected + m * k * ∑ τ,
          jetSize c (D.cutoffWeight τ) := by
    rw [hrem]
    simpa only [main, directionAmount_def, Parameters.placePrimeSum_def, gain, Nat.cast_lt]
      using hcancel
  rw [hcancel']
  have hcard : (D.aPlaces.card : ℝ) ≤ f := by
    exact_mod_cast (card_le_univ D.aPlaces)
  have hexcess := mul_le_mul_of_nonneg_left D.long_row_excess_le (Nat.cast_nonneg D.aPlaces.card)
  have herr := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ 32 * (a : ℝ) * log (D.b : ℝ) by positivity)
  linarith only [D.sum_liftRowCost_le, hexcess, herr]

end TauCeti.OneSidedBound.AdmissibleData
