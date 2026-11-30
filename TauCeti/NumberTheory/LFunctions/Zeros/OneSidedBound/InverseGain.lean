/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ChainPrimeGain
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.NormalizationBudget
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# The inverse gain factor of an admissible theta-lift chain

The rational factor removes the rounded net divisibility gain at each small nonsplit prime
and at the level prime. Its local norm gives the exact change in divisibility. At the real
place, the two separated cutoffs and the level window pay for rounding, without adding a
rounding-budget hypothesis to the logarithmic bound.

The normalization follows `New.Data.invGainFactor`, `New.Data.norm_invGainFactor` and
`New.Data.log_invGainFactor_le` in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean
-/

public noncomputable section

open Finset NumberField Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ} (D : AdmissibleData P C x)

/-- The large cutoff has logarithm at least `64`, independently of the vacuum bound. -/
theorem sixty_four_le_log_b : 64 ≤ log (D.b : ℝ) :=
  (le_max_left _ _).trans <|
    (P.max_le_constantBound C).trans (P.constantBound_le_log C D.constant_le)

/-- The upper level window bounds the logarithm of the level prime by `30m log b`,
where `m` is the dyadic chain length. -/
theorem log_levelPrime_le : log (D.N : ℝ) ≤ 30 * (2 : ℝ) ^ D.e * log D.b := by
  have hL := D.sixty_four_le_log_b
  have hL₁ : 1 ≤ log (D.b : ℝ) := by linarith
  have hlx := (le_self_pow₀ hL₁ (by decide : (100 : ℕ) ≠ 0)).trans D.log_b_pow_le
  have hx₁ := (Nat.le_self_pow (by decide : 10 ^ 6 ≠ 0) x).trans D.pow_x_le_x₁
  have hd : P.d ≤ D.x₁ := by
    exact_mod_cast (((le_max_left _ _).trans ((le_max_right _ _).trans
      (P.max_le_constantBound C))).trans (P.constantBound_le_log C D.constant_le)).trans
        (hlx.trans (Nat.cast_le.mpr hx₁))
  have hqb : P.q₁ (22 * D.e) * P.d ≤ D.b :=
    (Nat.mul_le_mul_left _ hd).trans (Nat.le_of_dvd D.b_pos D.order_mul_dvd_b)
  have hdisc := P.rootDiscr_mem_Icc (22 * D.e) (P.hostField (22 * D.e)) P.discr_baseField
  have hbπ : 2 * π ≤ (D.b : ℝ) := by
    linarith only [hL, pi_lt_four, log_le_self (Nat.cast_nonneg D.b)]
  have hcast {p : ℕ} (hp : p ∈ Set.Icc (D.b ^ 10) (D.b ^ 11)) :
      (p : ℝ) ∈ Set.Icc ((D.b : ℝ) ^ 10) ((D.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hm : 2 ≤ (2 : ℕ) ^ D.e := by
    simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) D.e_pos
  have hU := logLevelMin_twoCutoff_weights_mem_Icc univ D.bPlaces hm hx₁ hbπ
    ⟨hdisc.1, hdisc.2.trans (by exact_mod_cast hqb)⟩ (hcast D.p₀_mem) (hcast D.p₁_mem)
  have hN := D.log_N_mem.2.trans (add_le_add_left hU.2 _)
  push_cast at hN
  have hsqrt : √(log (D.b : ℝ)) ≤ log D.b := sqrt_le_self_iff.mpr (Or.inr hL₁)
  have hm₁ : 1 ≤ (2 : ℝ) ^ D.e := one_le_pow₀ (by norm_num)
  have hprod := le_mul_of_one_le_left (log_natCast_nonneg D.b) hm₁
  have hnonneg : 0 ≤ (2 : ℝ) ^ D.e * log D.b :=
    mul_nonneg (by positivity) (log_natCast_nonneg _)
  nlinarith only [hN, hsqrt, hprod, hnonneg]

/-- The finite set of primes at which the inverse gain factor rounds an exponent. -/
def normalizationPrimes : Finset Nat.Primes :=
  insert ⟨D.N, D.prime_N⟩ (smallNonsplitPrimes P.d D.x₁)

/-- Rounding is charged at the level prime and at the nonsplit primes below the second cutoff. -/
@[simp] theorem mem_normalizationPrimes {p : Nat.Primes} :
    p ∈ D.normalizationPrimes ↔ p.val = D.N ∨ p.val < D.x₁ ∧ legendreSym P.d p.val ≠ 1 :=
  (Finset.mem_insert (a := p) (b := (⟨D.N, D.prime_N⟩ : Nat.Primes))).trans
    (or_congr (Nat.Primes.coe_nat_inj p ⟨D.N, D.prime_N⟩).symm mem_smallNonsplitPrimes)

/-- The sum of the logarithms over all primes where rounding is charged fits in `b`. -/
theorem sum_log_normalizationPrimes_le :
    ∑ p ∈ D.normalizationPrimes, log (p.val : ℝ) ≤ D.b := by
  have hL := D.sixty_four_le_log_b
  have hL₁ : 1 ≤ log (D.b : ℝ) := by linarith only [hL]
  have hlx := (le_self_pow₀ hL₁ (by decide : (100 : ℕ) ≠ 0)).trans D.log_b_pow_le
  have hx₁ := (Nat.le_self_pow (by decide : 10 ^ 6 ≠ 0) x).trans D.pow_x_le_x₁
  have hX : log (D.b : ℝ) ≤ D.x₁ := hlx.trans (Nat.cast_le.mpr hx₁)
  have hX₆₄ : 64 ≤ (D.x₁ : ℝ) := hL.trans hX
  have hm : (2 : ℝ) ^ D.e ≤ D.x₁ := by exact_mod_cast D.chainLength_le_cutoff.trans hx₁
  have hN := D.log_levelPrime_le
  have hθ := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg D.x₁)).trans
    (mul_le_mul_of_nonneg_right log_four_le_two (Nat.cast_nonneg D.x₁))
  have hpow : (D.x₁ : ℝ) ^ (3 : ℕ) ≤ D.b := by
    exact_mod_cast (pow_le_pow_right₀ D.x₁_pos (by decide : 3 ≤ 10 ^ 6)).trans D.pow_x₁_le_b
  calc
    _ ≤ Chebyshev.theta D.x₁ + log (D.N : ℝ) :=
      (smallNonsplitPrimes P.d D.x₁).sum_insert_prime_log_le_theta_add_log ⟨D.N, D.prime_N⟩
        (fun _ hp ↦ Nat.cast_le.mpr (mem_smallNonsplitPrimes.mp hp).1.le)
    _ ≤ 2 * (D.x₁ : ℝ) + 30 * D.x₁ * D.x₁ :=
      add_le_add hθ (hN.trans (by gcongr))
    _ ≤ (D.x₁ : ℝ) ^ 3 := calc
      _ ≤ 32 * (D.x₁ : ℝ) ^ 2 := by
        have hsq := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ (D.x₁ : ℝ))
          (Nat.cast_nonneg D.x₁)
        nlinarith only [hsq]
      _ ≤ _ := by
        have h32 : (32 : ℝ) ≤ D.x₁ := by linarith only [hX₆₄]
        calc
          _ ≤ (D.x₁ : ℝ) * (D.x₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h32 (sq_nonneg _)
          _ = _ := (pow_succ' _ _).symm
    _ ≤ D.b := hpow

/-- The chain gain sums the local contributions of the long rows and of `k` direction rows
per place, once for each of the `m` lifts. The two weights come from the cutoffs and sparse set. -/
def primeGain (p : Nat.Primes) : ℝ :=
  let s := 22 * D.e
  let k := (3 : ℕ) ^ D.e' + 1 - 2 ^ D.e
  let a := x * D.b
  let A := univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1
  let κ := fun τ ↦ if τ ∈ D.bPlaces then (D.b : ℝ) else (a : ℝ) / D.x₁
  chainPrimeGain P.d a (2 ^ D.e) k A a κ (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ) p.val

/-- Expand the gain using the local prime-sum formula for the chain. -/
theorem primeGain_def (p : Nat.Primes) :
    let s := 22 * D.e
    let k := (3 : ℕ) ^ D.e' + 1 - 2 ^ D.e
    let a := x * D.b
    let A := univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1
    let κ := fun τ ↦ if τ ∈ D.bPlaces then (D.b : ℝ) else (a : ℝ) / D.x₁
    D.primeGain p =
      chainPrimeGain P.d a (2 ^ D.e) k A a κ (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ) p.val :=
  (rfl)

/-- A chain gain is a nonnegative sum of positive parts on prime powers. -/
theorem primeGain_nonneg (p : Nat.Primes) : 0 ≤ D.primeGain p := by
  rw [primeGain_def]
  exact chainPrimeGain_nonneg P.d p.val

/-- At a split prime, or at a prime at or above the second cutoff, there is no gain. -/
theorem primeGain_eq_zero_of_split_or_ge (p : Nat.Primes)
    (hp : legendreSym P.d p.val = 1 ∨ D.x₁ ≤ p.val) :
    D.primeGain p = 0 := by
  rw [primeGain_def]
  rcases hp with hsplit | hcut
  · exact chainPrimeGain_eq_zero_of_legendreSym_eq_one P.d hsplit
  · have hX : (0 : ℝ) < D.x₁ := Nat.cast_pos.mpr D.x₁_pos
    have hx₁ := (Nat.le_self_pow (by decide : 10 ^ 6 ≠ 0) x).trans D.pow_x_le_x₁
    have hx : (1 : ℝ) ≤ x := by exact_mod_cast D.x_pos
    have hab : (D.b : ℝ) ≤ ((x * D.b : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left D.b D.x_pos
    have hcap : ((x * D.b : ℕ) : ℝ) / D.x₁ ≤ D.b := by
      rw [div_le_iff₀ hX, Nat.cast_mul, mul_comm (D.b : ℝ)]
      gcongr
    have ha : (0 : ℝ) ≤ ((x * D.b : ℕ) : ℝ) := Nat.cast_nonneg _
    refine chainPrimeGain_eq_zero_of_le P.d (Nat.cast_le.mpr hcut) hX ha ?_ ?_
    · intro τ
      split_ifs
      · exact hcap
      · rfl
    · intro τ
      split_ifs
      · exact hab
      · exact div_le_self ha (hx.trans (Nat.cast_le.mpr hx₁))

/-- The positive rational scalar that removes the floor of the gain minus the prescribed loss
at the level prime and the small nonsplit primes. -/
def inverseGainFactor (loss : Nat.Primes → ℝ) : ℚ :=
  D.normalizationPrimes.inverseGainFactor D.primeGain loss

/-- The inverse gain factor is a finite product of reciprocal prime powers. -/
theorem inverseGainFactor_def (loss : Nat.Primes → ℝ) :
    D.inverseGainFactor loss =
      ∏ p ∈ D.normalizationPrimes, (p.val : ℚ) ^ (-⌊D.primeGain p - loss p⌋) :=
  Finset.inverseGainFactor_def ..

/-- The inverse gain factor is positive, even when some net gains are negative. -/
theorem inverseGainFactor_pos (loss : Nat.Primes → ℝ) : 0 < D.inverseGainFactor loss :=
  Finset.inverseGainFactor_pos ..

/-- The local norm records the rounded net gain at each normalization prime, and is one
at every other prime. -/
@[simp] theorem padicNorm_inverseGainFactor (loss : Nat.Primes → ℝ) (p : Nat.Primes) :
    padicNorm p.val (D.inverseGainFactor loss) =
      if p ∈ D.normalizationPrimes then (p.val : ℚ) ^ ⌊D.primeGain p - loss p⌋ else 1 :=
  p.padicNorm_inverseGainFactor D.normalizationPrimes D.primeGain loss

/-- If the prescribed losses fit in the error unit, the real logarithm of the inverse gain
factor is bounded by minus the small-prime gain plus the error unit and the rounding cost `b`.
The error unit is `f * (x * b) * (log b)^3`, with `f` the number of cyclotomic place labels. -/
theorem log_inverseGainFactor_le (loss : Nat.Primes → ℝ)
    (hloss : ∑ p ∈ D.normalizationPrimes, loss p * log (p.val : ℝ) ≤
      Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x * D.b : ℕ) : ℝ) * log (D.b : ℝ) ^ 3) :
    log (D.inverseGainFactor loss : ℝ) ≤
      -(∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p.val : ℝ)) +
        Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x * D.b : ℕ) : ℝ) * log (D.b : ℝ) ^ 3 + D.b := by
  have hgain : (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p.val : ℝ)) ≤
      ∑ p ∈ D.normalizationPrimes, D.primeGain p * log (p.val : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_insert _ _) fun p _ _ ↦
      mul_nonneg (D.primeGain_nonneg p) (log_natCast_nonneg _)
  have hround := (Finset.log_inverseGainFactor_sub_mem_Icc D.normalizationPrimes D.primeGain loss).2
  simp only [sub_mul, sum_sub_distrib] at hround
  rw [inverseGainFactor]
  linarith only [hround, hgain, D.sum_log_normalizationPrimes_le, hloss]

end TauCeti.OneSidedBound.AdmissibleData
