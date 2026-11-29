/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ChainPrimeGain
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.NormalizationBudget
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder

/-!
# Prime sums and gain cancellation on admissible theta-lift data

The direction-row cost subtracts a capped prime sum at each weight, whereas the long-row
cost subtracts the deviation of a second capped sum from its logarithmic main term.
The weighted prime gains restore both subtracted sums. The summation uses the small
nonsplit primes from the rational gain factor.

The normalizations follow `New.Data.mainAmount` and `New.Data.mainPrimeSum` in
`New/Reduction/PrimeSums.lean`, and the cancellation follows
`New.Data.mainAmount_sub_add_two_mul_sum_gain` in `New/UpperBound/Size/ArchimedeanSize.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open Finset Real
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {v : ℝ≥0} {x : ℕ}

/-- The long-row places, indexed by cyclotomic unit labels reducing to the identity. -/
def aPlaces (D : AdmissibleData P v x) : Finset (ZMod (P.q₁ (22 * D.e)))ˣ :=
  univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1

/-- A place carries a long row precisely when its base residue class is the identity. -/
@[simp] theorem mem_aPlaces (D : AdmissibleData P v x) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    τ ∈ D.aPlaces ↔ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 := by
  simp [aPlaces]

/-- The capped prime sum on the data, with the integral weights used in the lift diagrams. -/
noncomputable def primeSum (D : AdmissibleData P v x) (y : ℝ)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
  P.placePrimeSum (22 * D.e) (x * D.b)
    (fun σ ↦ ((if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) : ℝ)) y τ

/-- The capped sum has ambient order `x * b`, independently of the derivative order `y`. -/
theorem primeSum_def (D : AdmissibleData P v x) (y : ℝ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.primeSum y τ = P.placePrimeSum (22 * D.e) (x * D.b)
      (fun σ ↦ ((if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) : ℝ)) y τ := (rfl)

/-- The expected long-row prime sum, with the mean of the logarithms of the actual weights. -/
noncomputable def mainPrimeSum (D : AdmissibleData P v x) : ℝ :=
  (x * D.b : ℕ) * (log (x * D.b : ℕ) -
    (𝔼 σ : (ZMod (P.q₁ (22 * D.e)))ˣ, log (if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ)) +
    (logDerivMean P.d 1 1).re)

/-- The expected sum is the logarithmic main term at the order `x * b`. -/
theorem mainPrimeSum_def (D : AdmissibleData P v x) :
    D.mainPrimeSum = (x * D.b : ℕ) * (log (x * D.b : ℕ) -
      (𝔼 σ : (ZMod (P.q₁ (22 * D.e)))ˣ, log (if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ)) +
      (logDerivMean P.d 1 1).re) := (rfl)

/-- The logarithmic jet size at the principal level and archimedean scale of the data. -/
noncomputable def jetCost (D : AdmissibleData P v x) (j : ℕ) : ℝ :=
  jetSize (log ((D.p₀ * D.p₁ : ℕ) / P.jetScale (P.hostField (22 * D.e)))) j

/-- The scale in `jetCost` is the principal level divided by the host's archimedean scale. -/
theorem jetCost_def (D : AdmissibleData P v x) (j : ℕ) :
    D.jetCost j = jetSize (log ((D.p₀ * D.p₁ : ℕ) / P.jetScale (P.hostField (22 * D.e)))) j := (rfl)

/-- The main amount: in every direction subtract the capped prime sum from the corresponding
jet cost before multiplying by the chain length and the initial rank. -/
noncomputable def mainAmount (D : AdmissibleData P v x) : ℝ :=
  (2 ^ D.e : ℕ) * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) *
    ∑ σ : (ZMod (P.q₁ (22 * D.e)))ˣ,
      let κ := if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁
      D.jetCost κ - D.primeSum κ σ

/-- Expand the main amount into the direction-row deviations. -/
theorem mainAmount_def (D : AdmissibleData P v x) :
    D.mainAmount = (2 ^ D.e : ℕ) * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) *
      ∑ σ : (ZMod (P.q₁ (22 * D.e)))ˣ,
        let κ := if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁
        D.jetCost κ - D.primeSum κ σ := (rfl)

/-- The local gain of the whole chain, at the weights and ranks of the data. -/
noncomputable def primeGain (D : AdmissibleData P v x) (p : ℕ) : ℝ :=
  chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e) D.aPlaces (x * D.b : ℕ)
    (fun σ ↦ ((if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) : ℝ))
    (fun n σ ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * σ) p

/-- Express the local gain using the shared chain kernel at the actual weights. -/
theorem primeGain_def (D : AdmissibleData P v x) (p : ℕ) :
    D.primeGain p =
      chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e) D.aPlaces (x * D.b : ℕ)
        (fun σ ↦ ((if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) : ℝ))
        (fun n σ ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * σ) p := (rfl)

/-- On the admissible data, the integral caps agree with the two-cutoff analytic caps. -/
private theorem cast_weight_eq (D : AdmissibleData P v x) (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    ((if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) : ℝ) =
      if σ ∈ D.bPlaces then (x * D.b : ℕ) / (x : ℝ) else (x * D.b : ℕ) / (D.x₁ : ℝ) := by
  have hdiv := (dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b
  split_ifs
  · rw [Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr D.x_pos.ne')]
  · rw [Nat.cast_div (hdiv.trans (dvd_mul_left _ _)) (Nat.cast_ne_zero.mpr D.x₁_pos.ne')]

/-- The analytic total remainder is the sum of the actual long-row deviations. -/
theorem totalRemainder_eq_sum_sub_mainPrimeSum (D : AdmissibleData P v x) :
    P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) (x * D.b : ℕ) x D.x₁ =
      ∑ τ ∈ D.aPlaces, (D.primeSum (x * D.b : ℕ) τ - D.mainPrimeSum) := by
  simp only [Parameters.totalRemainder_def, aPlaces, primeSum_def, mainPrimeSum_def,
    Fintype.expect_eq_sum_div_card, cast_weight_eq]

/-- The weighted local gains exactly recover the prime sums from both kinds of rows.
The sum is over the small nonsplit primes of the rational gain factor. -/
theorem two_mul_sum_primeGain_mul_log (D : AdmissibleData P v x) :
    2 * (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p.val * log p.val) =
      (2 ^ D.e : ℕ) * ((∑ σ ∈ D.aPlaces, D.primeSum (x * D.b : ℕ) σ) +
        ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * ∑ σ : (ZMod (P.q₁ (22 * D.e)))ˣ,
          D.primeSum (if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) σ) := by
  have hx : x ≤ D.x₁ := (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x).trans D.pow_x_le_x₁
  have hxb : D.x₁ ≤ x * D.b :=
    ((Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) D.x₁).trans D.pow_x₁_le_b).trans
      (Nat.le_mul_of_pos_left _ D.x_pos)
  have hcaps (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
      (x * D.b : ℕ) / (D.x₁ : ℝ) ≤ ((if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) : ℝ) ∧
      ((if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ) : ℝ) ≤ (x * D.b : ℕ) := by
    rw [cast_weight_eq]
    split_ifs
    · exact ⟨div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast D.x_pos)
        (by exact_mod_cast hx), div_le_self (by positivity) (by exact_mod_cast D.x_pos)⟩
    · exact ⟨le_rfl, div_le_self (by positivity) (by exact_mod_cast D.x₁_pos)⟩
  -- The arithmetic kernel sums over natural numbers, but the gain factor uses prime subtypes.
  let e : Nat.Primes ↪ ℕ := ⟨(↑), Nat.Primes.coe_nat_injective⟩
  have hset : (smallNonsplitPrimes P.d D.x₁).map e =
      (Nat.primesLE (x * D.b)).filter (fun p : ℕ ↦ (p : ℝ) < D.x₁ ∧ legendreSym P.d p ≠ 1) := by
    ext p
    simp only [Finset.mem_map, mem_smallNonsplitPrimes, Finset.mem_filter, Nat.mem_primesLE,
      Nat.cast_lt]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨hq.1.le.trans hxb, q.property⟩, hq⟩
    · rintro ⟨⟨_, hp⟩, hx, hs⟩
      exact ⟨⟨p, hp⟩, ⟨hx, hs⟩, rfl⟩
  have hsum := Finset.sum_map (smallNonsplitPrimes P.d D.x₁) e (fun p ↦ D.primeGain p * log p)
  rw [hset] at hsum
  have he (p : Nat.Primes) : e p = (p : ℕ) := rfl
  simp only [he] at hsum
  rw [← hsum]
  simp only [primeGain_def, primeSum_def, Parameters.placePrimeSum_def]
  exact two_mul_sum_smallNonsplit_chainPrimeGain_mul_log P.d (by exact_mod_cast D.x₁_pos)
    (by positivity) (fun σ ↦ (hcaps σ).1) (fun σ ↦ (hcaps σ).2)

/-- Adding back the weighted gains leaves just the expected long-row cost and the
archimedean jet costs of the direction rows. -/
theorem mainAmount_sub_add_two_mul_sum_primeGain (D : AdmissibleData P v x) :
    D.mainAmount - (2 ^ D.e : ℕ) *
      P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) (x * D.b : ℕ) x D.x₁ +
      2 * (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p.val * log p.val) =
    ((2 ^ D.e : ℕ) : ℝ) * D.aPlaces.card * D.mainPrimeSum +
      (2 ^ D.e : ℕ) * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) *
        ∑ σ : (ZMod (P.q₁ (22 * D.e)))ˣ,
          D.jetCost (if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁) := by
  simp only [mainAmount_def, D.two_mul_sum_primeGain_mul_log,
    D.totalRemainder_eq_sum_sub_mainPrimeSum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  ring

end TauCeti.OneSidedBound.AdmissibleData
