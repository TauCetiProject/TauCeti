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
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrimeAdicGain
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# Divisibility normalization on admissible theta-lift data

The gains from the long rows and the direction rows vanish outside the small nonsplit
primes. A single positive rational factor removes the guaranteed gains after losses, with
the level prime included in the product to allow loss even there. The sum of logarithms of
these primes bounds the cost of rounding the net gains to integers. At the level prime the
net gain is just the negative of the loss, and the full allowed loss needs no rounding.

The normalization follows `New.Data.gain`, `New.Data.invGainFactor` and its estimates in
[lsernau/grh-lean, `New/Reduction/ShortAndEnough.lean`][short-proof]. The level-prime case
follows `New.Data.exists_colengthDvd_gaugeLe_compositeLift` in
[`New/UpperBound/Divisibility/LocalDivisibility.lean`][local-divisibility].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean
[local-divisibility]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean
-/

public section

open Finset Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The gain sums the local contributions on the long rows at class-one places and the
`k` direction rows at each place, once for each of the `m` lifts. -/
noncomputable def primeGain (p : Nat.Primes) : ℝ :=
  let s := 22 * D.e
  let A := univ.filter fun τ : (ZMod (P.q₁ s))ˣ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1
  let κ : (ZMod (P.q₁ s))ˣ → ℝ := fun τ ↦ ↑(if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ)
  chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e) A ((x : ℝ) * D.b) κ
    (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ) p.val

/-- Express the gain on the datum as a chain gain in cyclotomic unit coordinates. -/
theorem primeGain_def (p : Nat.Primes) :
    D.primeGain p =
      let s := 22 * D.e
      let A := univ.filter fun τ : (ZMod (P.q₁ s))ˣ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1
      let κ : (ZMod (P.q₁ s))ˣ → ℝ :=
        fun τ ↦ ↑(if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ)
      chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e) A ((x : ℝ) * D.b) κ
        (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ) p.val := (rfl)

/-- Split primes and primes at or above the second cutoff give no gain. -/
theorem primeGain_eq_zero_of_notMem_smallNonsplitPrimes {p : Nat.Primes}
    (hp : p ∉ smallNonsplitPrimes P.d D.x₁) : D.primeGain p = 0 := by
  rw [mem_smallNonsplitPrimes, not_and_or, not_lt, not_ne_iff] at hp
  rw [D.primeGain_def]
  rcases hp with hp | hp
  · have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
    have hdiv : D.x₁ ∣ x * D.b :=
      ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).mul_left x
    have hcast : ((x * D.b / D.x₁ : ℕ) : ℝ) = (x : ℝ) * D.b / D.x₁ := by
      rw [Nat.cast_div_charZero hdiv, Nat.cast_mul]
    have hlo : (x : ℝ) * D.b / D.x₁ ≤ D.b := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr D.x₁_pos)).2
      calc
        (x : ℝ) * D.b ≤ (D.x₁ : ℝ) * D.b := by gcongr
        _ = _ := mul_comm _ _
    have hhi : (D.b : ℝ) ≤ (x : ℝ) * D.b :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr D.x_pos)
    apply chainPrimeGain_eq_zero_of_le P.d (Nat.cast_le.mpr hp) (Nat.cast_pos.mpr D.x₁_pos)
      (mul_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg D.b))
    · intro τ
      split_ifs
      · exact hlo
      · exact hcast.ge
    · intro τ
      split_ifs
      · exact hhi
      · exact hcast.le.trans (hlo.trans hhi)
  · exact chainPrimeGain_eq_zero_of_legendreSym_eq_one P.d hp

/-- The rational scalar removing the rounded net gain, allowing loss at the level prime
as well as below the second cutoff. -/
noncomputable def inverseGainFactor (loss : Nat.Primes → ℝ) : ℚ :=
  (insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁)).inverseGainFactor
    D.primeGain loss

/-- The inverse gain factor uses only the small nonsplit primes and the level prime. -/
theorem inverseGainFactor_def (loss : Nat.Primes → ℝ) :
    D.inverseGainFactor loss =
      (insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁)).inverseGainFactor
        D.primeGain loss :=
  (rfl)

/-- The same positive rational factor is used at every place. -/
theorem inverseGainFactor_pos (loss : Nat.Primes → ℝ) : 0 < D.inverseGainFactor loss := by
  rw [D.inverseGainFactor_def]
  exact Finset.inverseGainFactor_pos _ _ _

/-- At a prime in the normalizing product the local norm recovers the rounded net gain.
At all other primes the scalar is a unit. -/
@[simp] theorem padicNorm_inverseGainFactor (p : Nat.Primes) (loss : Nat.Primes → ℝ) :
    padicNorm p.val (D.inverseGainFactor loss) =
      if p.val = D.N ∨ p ∈ smallNonsplitPrimes P.d D.x₁ then
        (p.val : ℚ) ^ ⌊D.primeGain p - loss p⌋ else 1 := by
  rw [D.inverseGainFactor_def, p.padicNorm_inverseGainFactor]
  exact if_congr (mem_insert.trans (or_congr_left Subtype.ext_iff)) rfl rfl

/-- The level prime does not occur among the small nonsplit primes, since it is beyond
the second cutoff. -/
@[simp] theorem levelPrime_notMem_smallNonsplitPrimes :
    (⟨D.N, D.prime_N⟩ : Nat.Primes) ∉ smallNonsplitPrimes P.d D.x₁ := by
  intro h
  exact D.x₁_lt_levelPrime.not_gt (mem_smallNonsplitPrimes.mp h).1

/-- The local prime-sum gain is zero at the selected level prime. -/
@[simp] theorem primeGain_levelPrime : D.primeGain ⟨D.N, D.prime_N⟩ = 0 :=
  D.primeGain_eq_zero_of_notMem_smallNonsplitPrimes D.levelPrime_notMem_smallNonsplitPrimes

/-- Separate the level-prime denominator clearing from the product at the small nonsplit
primes. If the level loss is an integer, the first factor is exactly that power of `N`. -/
theorem inverseGainFactor_eq_levelPrime_mul (loss : Nat.Primes → ℝ) :
    D.inverseGainFactor loss =
      (D.N : ℚ) ^ ⌈loss ⟨D.N, D.prime_N⟩⌉ *
        (smallNonsplitPrimes P.d D.x₁).inverseGainFactor D.primeGain loss := by
  let N : Nat.Primes := ⟨D.N, D.prime_N⟩
  let S := smallNonsplitPrimes P.d D.x₁
  let f (p : Nat.Primes) : ℚ := (p.val : ℚ) ^ (-⌊D.primeGain p - loss p⌋)
  have h := Finset.prod_insert (f := f) (s := S) (a := N)
    D.levelPrime_notMem_smallNonsplitPrimes
  rw [D.inverseGainFactor_def, Finset.inverseGainFactor_def]
  refine h.trans ?_
  simp only [f, N, S, D.primeGain_levelPrime, zero_sub, Int.floor_neg, neg_neg,
    Finset.inverseGainFactor_def]

/-- A normalized coefficient is integral at the level prime exactly when its local norm
is bounded by that prime raised to the ceiling of its loss. No loss at another prime
enters this test. -/
theorem inverseGainFactor_mul_mem_integers_iff_of_levelPrime
    (ι : PrimePadicIso) (hι : ι.prime = D.N) (loss : Nat.Primes → ℝ) {z : ℂ} :
    ((D.inverseGainFactor loss : ℚ) : ℂ) * z ∈ ι.integers ↔
      ‖ι.iso z‖ ≤ (D.N : ℝ) ^ ⌈loss ⟨D.N, D.prime_N⟩⌉ := by
  have hindex : (⟨ι.prime, ι.fact_prime.out⟩ : Nat.Primes) = ⟨D.N, D.prime_N⟩ :=
    Subtype.ext hι
  have h := ι.inverseGainFactor_mul_mem_integers_iff
    (insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁)) D.primeGain loss
    (z := z)
  dsimp only at h
  have hmem : (⟨ι.prime, ι.fact_prime.out⟩ : Nat.Primes) ∈
      insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁) :=
    hindex ▸ Finset.mem_insert_self _ _
  -- Match the conditional through the `Nat.Primes` subtype definition.
  erw [ite_eq_left hmem] at h
  rw [D.inverseGainFactor_def]
  refine h.trans ?_
  rw [hindex, D.primeGain_levelPrime]
  simp only [zero_sub, Int.floor_neg, neg_neg, hι]

/-- The full allowed loss `2 * m * f * b` is already integral, so the exact level-prime
norm threshold has that natural exponent, with `m = 2 ^ D.e` and `f` the place count. -/
theorem inverseGainFactor_allowedLoss_mul_mem_integers_iff_of_levelPrime
    (ι : PrimePadicIso) (hι : ι.prime = D.N) {z : ℂ} :
    let f := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ
    let loss (p : Nat.Primes) := allowedLoss P.d D.x₁ (2 ^ D.e) D.N f (x * D.b) D.b p.val
    ((D.inverseGainFactor loss : ℚ) : ℂ) * z ∈ ι.integers ↔
      ‖ι.iso z‖ ≤ (D.N : ℝ) ^ (2 * 2 ^ D.e * f * D.b) := by
  dsimp only
  rw [D.inverseGainFactor_mul_mem_integers_iff_of_levelPrime ι hι]
  have hcast :
      allowedLoss P.d D.x₁ (2 ^ D.e) D.N (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ)
        (x * D.b) D.b D.N =
          ((2 * 2 ^ D.e * Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * D.b : ℕ) : ℝ) := by
    rw [allowedLoss_levelPrime _ _ _ _ _ D.prime_N (Or.inr D.x₁_lt_levelPrime.le)]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast, Int.ceil_natCast, zpow_natCast]

/-- Chebyshev's theta bound and the level window pay for all the primes at which the gain
is rounded. -/
theorem theta_add_log_levelPrime_le : Chebyshev.theta D.x₁ + log (D.N : ℝ) ≤ D.b := by
  have hL := D.sixty_four_le_log_b
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hLx₁ : log (D.b : ℝ) ≤ D.x₁ := calc
    _ ≤ log (D.b : ℝ) ^ 100 := le_self_pow₀ (by linarith) (by decide)
    _ ≤ x := D.log_b_pow_le
    _ ≤ D.x₁ := Nat.cast_le.mpr hxx₁
  have hm : (2 : ℝ) ^ D.e ≤ D.x₁ := by
    exact_mod_cast D.chainLength_le_cutoff.trans hxx₁
  have hlog4 : log (4 : ℝ) ≤ 2 := by
    rw [Real.log_four_eq]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hθ : Chebyshev.theta D.x₁ ≤ 2 * (D.x₁ : ℝ) :=
    (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg _))
  have hN : log (D.N : ℝ) ≤ 30 * (D.x₁ : ℝ) ^ 2 := D.log_levelPrime_le.trans (by
    rw [sq, mul_assoc]; gcongr)
  have hx₁ : (64 : ℝ) ≤ D.x₁ := hL.trans hLx₁
  have hsq : (D.x₁ : ℝ) ≤ (D.x₁ : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by decide)
  calc
    _ ≤ 32 * (D.x₁ : ℝ) ^ 2 := by linarith only [hθ, hN, hsq]
    _ ≤ (D.x₁ : ℝ) ^ 3 := by
      calc
        _ ≤ (D.x₁ : ℝ) * (D.x₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
          (by linarith only [hx₁]) (sq_nonneg (D.x₁ : ℝ))
        _ = _ := (pow_succ' (D.x₁ : ℝ) 2).symm
    _ ≤ D.b := by
      exact_mod_cast (pow_le_pow_right₀ D.x₁_pos (by decide : 3 ≤ 10 ^ 6)).trans D.pow_x₁_le_b

/-- Summing the logarithms of the primes in the normalizing product costs at most `b`. -/
theorem sum_log_normalizationPrimes_le :
    (∑ p ∈ insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁),
      log (p.val : ℝ)) ≤ D.b :=
  ((smallNonsplitPrimes P.d D.x₁).sum_insert_prime_log_le_theta_add_log ⟨D.N, D.prime_N⟩
    (fun _ hp ↦ Nat.cast_le.mpr (mem_smallNonsplitPrimes.mp hp).1.le)).trans
    D.theta_add_log_levelPrime_le

/-- The inverse gain factor cancels the log-weighted prime gain up to the total loss
budget `f * a * (log b)^3` and the rounding cost `b`. Here `f` is the number of cyclotomic
place labels and `a = x * b`. -/
theorem log_inverseGainFactor_le_of_le_allowedLoss (loss : Nat.Primes → ℝ)
    (hloss : ∀ p ∈ insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁),
      loss p ≤ allowedLoss P.d D.x₁ (2 ^ D.e) D.N (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ)
        (x * D.b) D.b p.val) :
    log (D.inverseGainFactor loss : ℝ) ≤
      -(∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p : ℕ)) +
        (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) *
          log (D.b : ℝ) ^ 3 + D.b := by
  have hmR := pow_le_pow_left₀ (by positivity) D.length_mem.2 2
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)] at hmR
  have hm : ((2 : ℕ) ^ D.e) ^ 2 ≤ 4 * x := by exact_mod_cast hmR
  have hg := OneSidedBound.log_inverseGainFactor_le_of_le_allowedLoss P.d ⟨D.N, D.prime_N⟩
    D.primeGain loss D.sixty_four_le_log_b D.log_x₁_pow_le hm (by simpa using D.log_levelPrime_le)
    hloss
  rw [D.inverseGainFactor_def]
  have hsum : (∑ p ∈ insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁),
      D.primeGain p * log (p : ℕ)) =
      ∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p : ℕ) := by
    refine (sum_subset (subset_insert _ _) fun p _ hp ↦ ?_).symm
    rw [D.primeGain_eq_zero_of_notMem_smallNonsplitPrimes hp, zero_mul]
  -- Match the inserted sum up to the coercions on prime subtypes in the generic estimate.
  erw [hsum] at hg
  rw [Nat.cast_mul] at hg
  exact hg.trans (by
    rw [add_assoc]
    exact add_le_add_right D.theta_add_log_levelPrime_le _)

end TauCeti.OneSidedBound.AdmissibleData
