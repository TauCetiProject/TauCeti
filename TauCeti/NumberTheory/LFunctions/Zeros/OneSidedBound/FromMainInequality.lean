/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.MainInequalityData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AtIntegerCutoffs
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RealCutoff

/-!
# From the aggregate prime-sum inequality to the signed remainder bound

A bound for the total remainder over the cyclotomic places gives a one-sided bound at the
initial cutoff. `AdmissibleData.totalRemainder_eq_primeRemainder` supplies the two-cutoff
decomposition for admissible data. At the larger cutoff, both signed remainders are small by
logarithmic decay. Choosing admissible data with the prescribed growth of the cutoffs yields the
integer estimate, and floor interpolation then yields the real estimate used in the nonvanishing
criterion. One datum per large cutoff suffices; the two growth exponents can be chosen
independently.

The decomposition specializes `Parameters.totalRemainder_eq_primeRemainder` with the normalization
of `New.Data.totalRemainder_eq` in `New/Reduction/PrimeSums.lean` of [lsernau/grh-lean][prime-sums]
(revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).

This deduction corresponds to `New.Data.primeRemainder_le`,
`New.eventually_primeRemainder_natCast_le` and `New.eventually_primeRemainder_le_rpow` in
[lsernau/grh-lean, `New/Reduction/OneSidedBound.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean
[prime-sums]: https://github.com/lsernau/grh-lean/tree/72fead1/grh
-/

public section

open Filter Real
open scoped NNReal

namespace TauCeti.OneSidedBound

/-- At order `x * D.b`, the total remainder of admissible data is the sum of the signed
`q₀`-progression difference at `x` and `D.x₁` over the `b`-places and the modulus-one
remainder at `D.x₁` over the class-one places, scaled by the order. -/
theorem AdmissibleData.totalRemainder_eq_primeRemainder {P : Parameters} {vacuumBound : ℝ≥0}
    {x : ℕ} (D : AdmissibleData P vacuumBound x) :
    P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ =
      (x : ℝ) * D.b *
        ((D.bPlaces.card : ℝ) * (primeRemainder P.d P.q₀ x - primeRemainder P.d P.q₀ D.x₁) +
          ((Finset.univ.filter fun v ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) v = 1).card : ℝ) *
            primeRemainder P.d 1 D.x₁) := by
  have hx₁b : D.x₁ ≤ D.b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b
  have hcut : ⌊max (x : ℝ) D.x₁⌋₊ ≤ x * D.b := by
    rw [← Nat.cast_max, Nat.floor_natCast]
    exact max_le (Nat.le_mul_of_pos_right _ D.b_pos)
      (hx₁b.trans (Nat.le_mul_of_pos_left _ D.x_pos))
  exact P.totalRemainder_eq_primeRemainder D.bPlaces_class (by positivity)
    (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.x₁_pos) hcut

/-- The aggregate inequality for admissible data bounds the signed prime remainder at its
initial cutoff. The count of sparse places pays for the contribution of the modulus-one
remainder at the larger cutoff. -/
theorem AdmissibleData.primeRemainder_le_of_main_inequality {P : Parameters}
    {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    (hmain : (2 : ℝ) ^ D.e *
        P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ ≤
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 5) :
    primeRemainder P.d P.q₀ x ≤
      (P.q₀.totient : ℝ) * log D.b ^ 6 / (2 : ℝ) ^ D.e +
        |primeRemainder P.d P.q₀ D.x₁| + log D.b * |primeRemainder P.d 1 D.x₁| := by
  have hsize :
      ((Finset.univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1).card : ℝ) ≤
        D.bPlaces.card * log D.b := by
    rw [← Fintype.card_subtype, P.card_unitsMap_q₁_fiber]
    exact D.towerDeg_le
  exact P.primeRemainder_le_of_totalRemainder_bound
    (mul_pos (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.b_pos))
    (by positivity) hsize D.totalRemainder_eq_primeRemainder hmain

/-- One admissible datum per large integer cutoff suffices for the one-sided power bound.
The upper growth exponent `ε` for `log b` gives the exponent loss `6 * ε`; the lower growth
exponent `η` for `log x₁` only needs to be positive. The vacuum bound may vary with the datum. -/
theorem Parameters.eventually_primeRemainder_natCast_le_of_main_inequality_data (P : Parameters)
    {ε η : ℝ} (hη : 0 < η) (hmain : P.HasMainInequalityData ε η) :
    ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (64 * (P.q₀.totient : ℝ) + 3) * (x : ℝ) ^ (-(1 / 2) + 6 * ε) := by
  rw [P.hasMainInequalityData_iff] at hmain
  have hε : 0 ≤ ε := by
    obtain ⟨x, hx, bound, D, _, hb, _⟩ := ((eventually_ge_atTop (1 : ℕ)).and hmain).exists
    have hlog : 64 ≤ log (D.b : ℝ) := (le_max_left _ _).trans
      ((P.max_le_constantBound bound).trans (P.constantBound_le_log bound D.constant_le))
    by_contra! h
    have hpow := rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx) h.le
    rw [rpow_zero] at hpow
    linarith
  obtain ⟨B, hB⟩ := exists_nat_ge (4 / η)
  have hB' : 4 ≤ η * (B : ℝ) := by
    simpa only [mul_comm (B : ℝ)] using (div_le_iff₀ hη).mp hB
  have hd : P.d ≠ 2 := fun h ↦ by simpa [h] using P.d_mod_eight
  have hq : P.q₀.Coprime P.d := (P.coprime_q₁_d 0).coprime_dvd_left (P.q₀_dvd_q₁ 0)
  apply P.eventually_primeRemainder_natCast_le_of_totalRemainder_bound hε hB'
    (eventually_abs_primeRemainder_le_log_rpow P.d P.q₀ hd hq B)
    (eventually_abs_primeRemainder_le_log_rpow P.d 1 hd (Nat.coprime_one_left _) B)
  filter_upwards [hmain] with x hx
  obtain ⟨_, D, hx₁, hb, hD⟩ := hx
  have hx₁b : D.x₁ ≤ D.b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b
  refine ⟨22 * D.e, D.x₁, D.b, 2 ^ D.e, D.bPlaces,
    hx₁b.trans (Nat.le_mul_of_pos_left _ D.x_pos), hx₁, hb, ?_, D.bPlaces_class, ?_, ?_⟩
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.1
  · rw [← Fintype.card_subtype, P.card_unitsMap_q₁_fiber]
    exact D.towerDeg_le
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hD

/-- The real-cutoff bound follows if, for every positive upper growth exponent `ε` for
`log b`, the main inequality has eventual witnesses with `log x₁ ≥ x^η - 1` for some positive
`η`. Both logarithmic bounds must hold on the same datum as the inequality. The vacuum bound
may vary with the datum, and `η` may depend on `ε`. -/
theorem Parameters.eventually_primeRemainder_le_rpow_of_main_inequality_data (P : Parameters)
    (hmain : ∀ ε : ℝ, 0 < ε → ∃ η > 0, P.HasMainInequalityData ε η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε) := by
  refine eventually_primeRemainder_le_rpow P.d P.q₀
    (C := 64 * (P.q₀.totient : ℝ) + 3) ?_ hε
  intro δ hδ _
  obtain ⟨η, hη, hdata⟩ := hmain δ hδ
  exact P.eventually_primeRemainder_natCast_le_of_main_inequality_data hη hdata

/-- If the main inequality holds on all admissible data at sufficiently large integer cutoffs
for a fixed vacuum bound, the signed prime remainder has the upper bound
`(64 * φ(q₀) + 3) * x ^ (-1/2 + 6ε)` for any `ε > 0`. The decay at the second cutoff is
unconditional. -/
theorem Parameters.eventually_primeRemainder_natCast_le_of_main_inequality (P : Parameters)
    {vacuumBound : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hmain : ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x,
      (2 : ℝ) ^ D.e *
          P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ ≤
        (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 5) :
    ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (64 * (P.q₀.totient : ℝ) + 3) * (x : ℝ) ^ (-(1 / 2) + 6 * ε) := by
  let η := min (1 / 200) ε
  have hη : 0 < η := lt_min (by norm_num) hε
  have hη' : η < 1 / 100 := (min_le_left _ _).trans_lt (by norm_num)
  have hdata : P.HasMainInequalityData η (η / 6) := by
    rw [P.hasMainInequalityData_iff]
    filter_upwards [P.eventually_exists_admissible_data vacuumBound hη hη', hmain] with x hx hD
    obtain ⟨D, _, _, _, _, hx₁, _, hb⟩ := hx
    exact ⟨vacuumBound, D, hx₁, hb, hD D⟩
  have hsmall := P.eventually_primeRemainder_natCast_le_of_main_inequality_data
    (by positivity) hdata
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with x hx hx₁
  exact hx.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx₁)
      (by linarith [min_le_right (1 / 200 : ℝ) ε])) (by positivity))

/-- If the main inequality holds for all admissible data with a fixed vacuum bound at
sufficiently large integer cutoffs, then the signed prime remainder satisfies the one-sided
bound at real cutoffs with any positive exponent loss. -/
theorem Parameters.eventually_primeRemainder_le_rpow_of_main_inequality (P : Parameters)
    {vacuumBound : ℝ≥0}
    (hmain : ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x,
      (2 : ℝ) ^ D.e *
          P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ ≤
        (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 5)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε) := by
  exact eventually_primeRemainder_le_rpow P.d P.q₀
    (fun δ hδ _ ↦ P.eventually_primeRemainder_natCast_le_of_main_inequality hδ hmain) hε

end TauCeti.OneSidedBound
