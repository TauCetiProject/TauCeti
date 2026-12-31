/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.PrimeGain
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.NormalizationBudget
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrimeAdicGain
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.PrimeBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# Divisibility normalization on admissible theta-lift data

The gains from the long rows and the direction rows vanish outside the small nonsplit
primes. A single positive rational factor removes the guaranteed gains after losses, with
the level prime included in the product to allow loss even there. The sum of logarithms of
these primes bounds the cost of rounding the net gains to integers. At the level prime the
net gain is just the negative of the loss, and the full allowed loss needs no rounding.
The direction weights lie between `1` and `x * b`, so the totals of the local prime sums at
the cutoff `x * b` are the totals without cutoff (`localPrimeSumTotal_eq_sum_localPrimeSum`).

The gain and its support follow lsernau/grh-lean's `New.Data.gain` in [ShortColumns.lean][gain]
and `New.Data.gain_eq_zero` in [Estimates.lean][gain-support]. The factor and its estimates
follow `New.Data.invGainFactor`, `New.Data.norm_invGainFactor` and `New.Data.log_invGainFactor_le`
in [ShortAndEnough.lean][short-proof]. The level-prime case follows
`New.Data.exists_colengthDvd_gaugeLe_compositeLift` in [LocalDivisibility.lean][local-divisibility].

[gain]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
[gain-support]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/Estimates.lean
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
  chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e) D.aPlaces (x * D.b : ℕ)
    (fun τ ↦ D.cutoffWeight τ) (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ) p.val

/-- Express the gain on the datum as a chain gain in cyclotomic unit coordinates.
See `chainPrimeGain_def` for the local row sums. -/
theorem primeGain_def (p : Nat.Primes) :
    D.primeGain p =
      let s := 22 * D.e
      chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e) D.aPlaces (x * D.b : ℕ)
        (fun τ ↦ D.cutoffWeight τ) (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ) p.val := (rfl)

/-- A split prime contributes no gain. -/
@[simp] theorem primeGain_eq_zero_of_legendreSym_eq_one {p : Nat.Primes}
    (hp : legendreSym P.d p.val = 1) : D.primeGain p = 0 := by
  rw [D.primeGain_def]
  exact chainPrimeGain_eq_zero_of_legendreSym_eq_one P.d hp

/-- A prime at or above the second cutoff contributes no gain. -/
@[simp] theorem primeGain_eq_zero_of_x₁_le {p : Nat.Primes} (hp : D.x₁ ≤ p.val) :
    D.primeGain p = 0 := by
  rw [D.primeGain_def]
  exact chainPrimeGain_eq_zero_of_le P.d (Nat.cast_le.mpr hp) (Nat.cast_pos.mpr D.x₁_pos)
    (Nat.cast_nonneg _) (fun τ ↦ (D.cast_cutoffWeight_mem_Icc τ).1)
    (fun τ ↦ (D.cast_cutoffWeight_mem_Icc τ).2)

/-- Split primes and primes at or above the second cutoff give no gain. -/
theorem primeGain_eq_zero_of_notMem_smallNonsplitPrimes {p : Nat.Primes}
    (hp : p ∉ smallNonsplitPrimes P.d D.x₁) : D.primeGain p = 0 := by
  rw [D.primeGain_def]
  exact chainPrimeGain_eq_zero_of_notMem_smallNonsplitPrimes P.d hp D.x₁_pos
    (Nat.cast_nonneg _) (fun τ ↦ (D.cast_cutoffWeight_mem_Icc τ).1)
    (fun τ ↦ (D.cast_cutoffWeight_mem_Icc τ).2)

/-- On the datum, the totals `S_p` of the local prime sums at the cutoff `x * b` need no cutoff:
every direction weight is at most `x * b` and at least `1`, as `x₁` divides `x * b`. -/
theorem localPrimeSumTotal_eq_sum_localPrimeSum (p : ℕ) :
    let next : ℕ → (ZMod (P.q₁ (22 * D.e)))ˣ → (ZMod (P.q₁ (22 * D.e)))ˣ :=
      fun n τ ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * τ
    localPrimeSumTotal P.d (x * D.b) (fun τ ↦ (D.cutoffWeight τ : ℝ)) next p =
      ∑ σ, localPrimeSum P.d p
        (fun n ↦ max ((D.cutoffWeight σ : ℝ) / n - D.cutoffWeight (next n σ)) 0) := by
  intro next
  have hpos : 0 < x * D.b := Nat.mul_pos D.x_pos D.b_pos
  have hone (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : (1 : ℝ) ≤ D.cutoffWeight τ :=
    Nat.one_le_cast.2 ((Nat.div_pos (Nat.le_of_dvd hpos D.x₁_dvd_mul_b) D.x₁_pos).trans_le
      (D.cutoffWeight_mem_Icc τ).1)
  refine OneSidedBound.localPrimeSumTotal_eq_sum_localPrimeSum P.d (fun _ ↦ Nat.cast_nonneg _)
    (fun σ τ ↦ ((div_le_one (by positivity)).2 ?_).trans (hone τ)) p
  exact (D.cast_cutoffWeight_mem_Icc σ).2.trans (le_add_of_nonneg_right zero_le_one)

/-- The primes where the normalization rounds the net gain. -/
noncomputable def normalizationPrimes : Finset Nat.Primes :=
  insert ⟨D.N, D.prime_N⟩ (smallNonsplitPrimes P.d D.x₁)

/-- The normalization primes are the level prime and the small nonsplit primes. -/
theorem normalizationPrimes_def : D.normalizationPrimes =
    insert ⟨D.N, D.prime_N⟩ (smallNonsplitPrimes P.d D.x₁) := (rfl)

/-- A prime enters the normalizing product if it is the level prime or is small and nonsplit. -/
@[simp] theorem mem_normalizationPrimes {p : Nat.Primes} :
    p ∈ D.normalizationPrimes ↔ p.val = D.N ∨ p ∈ smallNonsplitPrimes P.d D.x₁ := by
  rw [D.normalizationPrimes_def]
  exact mem_insert.trans (or_congr_left Subtype.ext_iff)

/-- Outside `D.normalizationPrimes`, `D.primeGain` vanishes, so if `r ≤ 0` when
`p ∉ D.normalizationPrimes`, then `p ^ (r - D.primeGain p)` is bounded by the indicator-gated
threshold that is `1` off `D.normalizationPrimes`. -/
theorem rpow_sub_primeGain_le_ite (p : Nat.Primes) {r : ℝ}
    (hr : p ∉ D.normalizationPrimes → r ≤ 0) :
    (p.val : ℝ) ^ (r - D.primeGain p) ≤
      if p ∈ D.normalizationPrimes then
        (p.val : ℝ) ^ (r - D.primeGain p)
      else 1 := by
  split_ifs with hp
  · exact le_rfl
  · have hns : p ∉ smallNonsplitPrimes P.d D.x₁ :=
      fun h ↦ hp (D.mem_normalizationPrimes.mpr (Or.inr h))
    have hgain0 : D.primeGain p = 0 :=
      D.primeGain_eq_zero_of_notMem_smallNonsplitPrimes hns
    have hp_one : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
    exact Real.rpow_le_one_of_one_le_of_nonpos hp_one (by linarith only [hgain0, hr hp])

/-- The rational scalar removing the rounded net gain, allowing loss at the level prime
as well as below the second cutoff. -/
noncomputable def inverseGainFactor (loss : Nat.Primes → ℝ) : ℚ :=
  D.normalizationPrimes.inverseGainFactor D.primeGain loss

/-- Express the inverse gain factor directly in terms of `D.normalizationPrimes`. -/
theorem inverseGainFactor_eq (loss : Nat.Primes → ℝ) :
    D.inverseGainFactor loss = D.normalizationPrimes.inverseGainFactor D.primeGain loss :=
  (rfl)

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
  rw [inverseGainFactor, p.padicNorm_inverseGainFactor]
  exact if_congr D.mem_normalizationPrimes rfl rfl

/-- The local norm is the exact rounded net gain at `p`, even outside the product, provided
`⌊-loss p⌋ = 0` there. This applies in particular to losses supported on the normalization
primes. -/
theorem padicNorm_inverseGainFactor_of_floor_neg_eq_zero (p : Nat.Primes)
    (loss : Nat.Primes → ℝ) (h : p ∉ D.normalizationPrimes → ⌊-loss p⌋ = 0) :
    padicNorm p.val (D.inverseGainFactor loss) = (p.val : ℚ) ^ ⌊D.primeGain p - loss p⌋ := by
  rw [inverseGainFactor, p.padicNorm_inverseGainFactor]
  split_ifs with hp
  · rfl
  · have hs : p ∉ smallNonsplitPrimes P.d D.x₁ :=
      fun hs ↦ hp (D.mem_normalizationPrimes.mpr (Or.inr hs))
    rw [D.primeGain_eq_zero_of_notMem_smallNonsplitPrimes hs, zero_sub, h hp, zpow_zero]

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
  let p : Nat.Primes := ⟨ι.prime, ι.fact_prime.out⟩
  let S := insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁)
  have hindex : p = ⟨D.N, D.prime_N⟩ := Subtype.ext hι
  have hmem : p ∈ S := hindex ▸ Finset.mem_insert_self _ _
  rw [D.inverseGainFactor_def]
  refine (ι.inverseGainFactor_mul_mem_integers_iff S D.primeGain loss (z := z)).trans ?_
  -- Substitute the let-bound prime while retaining the `Nat.Primes` type.
  change (‖ι.iso z‖ ≤ if p ∈ S then (ι.prime : ℝ) ^ (-⌊D.primeGain p - loss p⌋) else 1) ↔ _
  rw [ite_eq_left hmem, hindex, D.primeGain_levelPrime]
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
  have hxx₁ := D.x_le_x₁_and_x₁_le_b.1
  have hx := D.three_pow_eight_le_cutoff
  refine theta_add_log_le_of_pow_le (m := 2 ^ D.e) ?_ ?_ ?_ (by simpa using D.log_N_le)
  · exact_mod_cast (by omega : 2 ≤ D.x₁)
  · exact_mod_cast D.pow_x₁_le_b_of_le (by decide : 18 ≤ 10 ^ 6)
  · exact_mod_cast D.chainLength_sq_mem.2.trans (Nat.mul_le_mul_left 4 hxx₁)

/-- Summing the logarithms of the primes in the normalizing product costs at most `b`. -/
theorem sum_log_normalizationPrimes_le :
    ∑ p ∈ D.normalizationPrimes, log (p.val : ℝ) ≤ D.b := by
  rw [D.normalizationPrimes_def]
  exact ((smallNonsplitPrimes P.d D.x₁).sum_insert_prime_log_le_theta_add_log ⟨D.N, D.prime_N⟩
    (fun _ hp ↦ Nat.cast_le.mpr (mem_smallNonsplitPrimes.mp hp).1.le)).trans
    D.theta_add_log_levelPrime_le

/-- If the sum of `loss p * log p` over the normalization primes (including the level prime)
is at most `errorUnit = f * (x * b) * (log b)^3`, the log factor is bounded by the negative
small-prime log-weighted gain plus that budget and the rounding cost `b`. Here `f` is the place
count. -/
theorem log_inverseGainFactor_le (loss : Nat.Primes → ℝ)
    (hloss : ∑ p ∈ D.normalizationPrimes, loss p * log (p.val : ℝ) ≤ D.errorUnit) :
    log (D.inverseGainFactor loss : ℝ) ≤
      -(∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p.val : ℝ)) +
        D.errorUnit + D.b := by
  have hsubset : smallNonsplitPrimes P.d D.x₁ ⊆ D.normalizationPrimes := by
    rw [D.normalizationPrimes_def]
    exact subset_insert _ _
  rw [inverseGainFactor]
  exact D.normalizationPrimes.log_inverseGainFactor_le_of_subset D.primeGain loss hsubset
    (fun p _ hp ↦ (D.primeGain_eq_zero_of_notMem_smallNonsplitPrimes hp).ge)
    hloss D.sum_log_normalizationPrimes_le

/-- The inverse gain factor cancels the log-weighted prime gain up to the total loss
budget `errorUnit = f * a * (log b)^3` and the rounding cost `b`. Here `f` is the number of
cyclotomic place labels and `a = x * b`. -/
theorem log_inverseGainFactor_le_of_le_allowedLoss (loss : Nat.Primes → ℝ)
    (hloss : ∀ p ∈ insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁),
      loss p ≤ allowedLoss P.d D.x₁ (2 ^ D.e) D.N (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ)
        (x * D.b) D.b p.val) :
    log (D.inverseGainFactor loss : ℝ) ≤
      -(∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log (p : ℕ)) +
        D.errorUnit + D.b := by
  have hg := OneSidedBound.log_inverseGainFactor_le_of_le_allowedLoss P.d ⟨D.N, D.prime_N⟩
    D.primeGain loss D.sixty_four_le_log_b D.log_x₁_pow_le D.chainLength_sq_mem.2
    (by simpa using D.log_N_le) hloss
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
    rw [errorUnit_def, errorScale_def, add_assoc]
    exact add_le_add_right D.theta_add_log_levelPrime_le _)

end TauCeti.OneSidedBound.AdmissibleData
