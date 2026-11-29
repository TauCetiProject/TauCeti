/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ChainPrimeGain
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.NormalizationBudget
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant

/-!
# Prime-gain normalization on admissible data

The rational normalization removes the rounded net gain at the small nonsplit primes and
the level prime. The level prime has no gain, but its loss can contribute to the product.
The logarithm of the normalizing factor is bounded by minus the gain sum plus the prescribed
loss budget and a rounding cost of at most the large cutoff.

The product and budget follow `New.Data.invGainFactor` and `New.Data.log_invGainFactor_le` in
`grh/src/New/Reduction/ShortAndEnough.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New
-/

public noncomputable section

open Finset NumberField Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The chain gain from the long rows at the labels of class one and the direction rows
with the two-cutoff weights. -/
def primeGain (p : ℕ) : ℝ :=
  chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e)
    (univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1) (x * D.b : ℕ)
    (fun τ ↦ (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ))
    (fun n τ ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * τ) p

/-- Express the gain in terms of the local prime sums of the chain. -/
theorem primeGain_def (p : ℕ) : D.primeGain p =
    chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e)
      (univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1) (x * D.b : ℕ)
      (fun τ ↦ (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ))
      (fun n τ ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * τ) p := (rfl)

/-- The level prime has zero gain, since it is congruent to `1` modulo `d`. -/
@[simp] theorem primeGain_level : D.primeGain D.N = 0 := by
  have hd : P.d ∣ P.q₂ (22 * D.e) ^ 2 := (dvd_mul_left P.d _).trans
    ((P.q₁_mul_d_dvd_q₂ (22 * D.e)).trans (dvd_pow_self _ two_ne_zero))
  have hN := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (D.N_modEq.of_dvd hd)
  have hχ : legendreSym P.d D.N = 1 := by
    simpa only [legendreSym, Int.cast_natCast, Nat.cast_one, map_one] using
      congrArg (quadraticChar (ZMod P.d)) hN
  rw [primeGain_def, chainPrimeGain_eq_zero_of_legendreSym_eq_one _ hχ]

/-- The product of inverse rounded net gains on the small nonsplit primes and the level
prime. The loss at the level prime is retained even though its gain vanishes. -/
def inverseGainFactor (loss : Nat.Primes → ℝ) : ℚ :=
  (insert ⟨D.N, D.prime_N⟩ (smallNonsplitPrimes P.d D.x₁)).inverseGainFactor
    (fun p ↦ D.primeGain p.val) loss

/-- Express the normalizing factor using the finite prime-product API. -/
theorem inverseGainFactor_def (loss : Nat.Primes → ℝ) : D.inverseGainFactor loss =
    (insert ⟨D.N, D.prime_N⟩ (smallNonsplitPrimes P.d D.x₁)).inverseGainFactor
      (fun p ↦ D.primeGain p.val) loss := (rfl)

/-- The normalizing scalar is a positive rational number for every choice of local losses. -/
theorem inverseGainFactor_pos (loss : Nat.Primes → ℝ) : 0 < D.inverseGainFactor loss := by
  rw [D.inverseGainFactor_def]
  exact Finset.inverseGainFactor_pos _ _ _

private theorem log_bounds : 64 ≤ log (D.b : ℝ) ∧ log (D.b : ℝ) ≤ x := by
  have hC := P.constantBound_le_log vacuumBound D.constant_le
  have hL : 64 ≤ log (D.b : ℝ) :=
    ((le_max_left _ _).trans (P.max_le_constantBound vacuumBound)).trans hC
  exact ⟨hL, (le_self_pow₀ (by linarith : 1 ≤ log (D.b : ℝ)) (by decide : 100 ≠ 0)).trans
    D.log_b_pow_le⟩

private theorem x_le_x₁ : x ≤ D.x₁ :=
  (Nat.le_self_pow (by decide : 10 ^ 6 ≠ 0) x).trans D.pow_x_le_x₁

private theorem log_level_le : log (D.N : ℝ) ≤ 30 * (2 ^ D.e : ℕ) * log (D.b : ℝ) := by
  have hb : 2 * π ≤ (D.b : ℝ) := by
    linarith [Real.pi_lt_four, Real.log_le_self (Nat.cast_nonneg D.b), D.log_bounds.1]
  have hC := P.constantBound_le_log vacuumBound D.constant_le
  have hd : (P.d : ℝ) ≤ D.x₁ := calc
    _ ≤ P.constantBound vacuumBound :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (P.max_le_constantBound vacuumBound))
    _ ≤ log (D.b : ℝ) := hC
    _ ≤ x := D.log_bounds.2
    _ ≤ D.x₁ := Nat.cast_le.mpr D.x_le_x₁
  have hprod : P.q₁ (22 * D.e) * D.x₁ ≤ D.b := Nat.le_of_dvd D.b_pos D.order_mul_dvd_b
  have hdisc := P.rootDiscr_mem_Icc (22 * D.e) (P.hostField (22 * D.e)) P.discr_baseField
  have hD : rootDiscr (P.hostField (22 * D.e)) ∈ Set.Icc 1 (D.b : ℝ) :=
    ⟨hdisc.1, hdisc.2.trans ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans
      (by exact_mod_cast hprod))⟩
  have hm : 2 ≤ (2 : ℕ) ^ D.e := by
    simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) D.e_pos
  have hcast {p : ℕ} (hp : p ∈ Set.Icc (D.b ^ 10) (D.b ^ 11)) :
      (p : ℝ) ∈ Set.Icc ((D.b : ℝ) ^ 10) ((D.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hU := logLevelMin_twoCutoff_weights_mem_Icc univ D.bPlaces hm D.x_le_x₁ hb hD
    (hcast D.p₀_mem) (hcast D.p₁_mem)
  have hsqrt : √(log (D.b : ℝ)) ≤ log (D.b : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith [D.log_bounds.1]))
  have hm₁ : (1 : ℝ) ≤ ((2 ^ D.e : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (2 : ℕ) ^ D.e)
  have hlog : log (D.b : ℝ) ≤ ((2 ^ D.e : ℕ) : ℝ) * log (D.b : ℝ) :=
    le_mul_of_one_le_left (Real.log_natCast_nonneg _) hm₁
  refine D.log_N_mem.2.trans ((add_le_add hU.2 (hsqrt.trans hlog)).trans ?_)
  nlinarith only [mul_nonneg (Nat.cast_nonneg (2 ^ D.e)) (Real.log_natCast_nonneg D.b)]

private theorem rounding_cost_le : Chebyshev.theta D.x₁ + log (D.N : ℝ) ≤ D.b := by
  have hlog : log (D.b : ℝ) ≤ D.x₁ := D.log_bounds.2.trans (Nat.cast_le.mpr D.x_le_x₁)
  have hX : (64 : ℝ) ≤ D.x₁ := D.log_bounds.1.trans hlog
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast D.x_pos
  have hm : ((2 ^ D.e : ℕ) : ℝ) ≤ 2 * D.x₁ := calc
    _ ≤ 2 * √(x : ℝ) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.2
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_self_iff.mpr (Or.inr hx)).trans (Nat.cast_le.mpr D.x_le_x₁)) (by norm_num)
  have hlevel : log (D.N : ℝ) ≤ 60 * (D.x₁ : ℝ) ^ 2 := calc
    _ ≤ 30 * ((2 ^ D.e : ℕ) : ℝ) * log (D.b : ℝ) := D.log_level_le
    _ ≤ 30 * (2 * (D.x₁ : ℝ)) * D.x₁ := by gcongr
    _ = _ := by ring
  have hθ : Chebyshev.theta D.x₁ ≤ 2 * D.x₁ :=
    (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right Real.log_four_le_two (Nat.cast_nonneg _))
  have hb : (D.x₁ : ℝ) ^ 3 ≤ D.b :=
    (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ D.x₁) (by decide : 3 ≤ 10 ^ 6)).trans
      (by exact_mod_cast D.pow_x₁_le_b)
  nlinarith only [hlevel, hθ, hb,
    mul_le_mul_of_nonneg_right hX (sq_nonneg (D.x₁ : ℝ)), sq_nonneg ((D.x₁ : ℝ) - 1)]

/-- For losses bounded by the chain's local allowances, the log normalization on these
admissible data removes the log-weighted gains up to the error unit and one large cutoff.
No extra size hypothesis on the selected level prime is needed. -/
theorem log_inverseGainFactor_le (loss : Nat.Primes → ℝ)
    (hloss : ∀ p ∈ insert ⟨D.N, D.prime_N⟩ (smallNonsplitPrimes P.d D.x₁),
      loss p ≤ allowedLoss P.d D.x₁ (2 ^ D.e) D.N ((P.q₁ (22 * D.e)).totient) (x * D.b) D.b p.val) :
    log (D.inverseGainFactor loss : ℝ) ≤
      -(∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p.val * log p.val) +
        ((P.q₁ (22 * D.e)).totient : ℝ) * (x * D.b : ℕ) * log (D.b : ℝ) ^ 3 + D.b := by
  have hm : (2 ^ D.e : ℕ) ^ 2 ≤ 4 * x := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ D.e) D.length_mem.2 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg x)] at h
    exact_mod_cast h
  have h := log_inverseGainFactor_le_of_le_allowedLoss P.d ⟨D.N, D.prime_N⟩
    (fun p ↦ D.primeGain p.val) loss D.log_bounds.1 D.log_x₁_pow_le hm D.log_level_le hloss
  have hsum : ∑ p ∈ insert ⟨D.N, D.prime_N⟩ (smallNonsplitPrimes P.d D.x₁),
      D.primeGain p.val * log p.val =
      ∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p.val * log p.val := by
    symm
    refine Finset.sum_subset (Finset.subset_insert ..) fun p hp hp' ↦ ?_
    have heq := (Finset.mem_insert.mp hp).resolve_right hp'
    subst p
    simp only [D.primeGain_level, zero_mul]
  rw [← D.inverseGainFactor_def] at h
  rw [hsum] at h
  linarith only [h, D.rounding_cost_le]

end TauCeti.OneSidedBound.AdmissibleData
