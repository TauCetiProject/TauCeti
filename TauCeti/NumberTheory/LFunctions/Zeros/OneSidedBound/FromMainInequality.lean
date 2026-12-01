/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegerEstimate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeRemainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RealCutoffs
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TwoCutoffs

/-!
# From the aggregate prime-sum inequality to the signed remainder bound

A bound for the total remainder over the cyclotomic places gives a one-sided bound at the
initial cutoff. The two signed remainders at the larger cutoff are small by logarithmic
decay. Choosing admissible data with the prescribed growth of the cutoffs yields the integer
estimate, and floor interpolation then yields the real estimate used in the nonvanishing
criterion.

This deduction corresponds to `New.Data.primeRemainder_le`,
`New.eventually_primeRemainder_natCast_le` and `New.eventually_primeRemainder_le_rpow` in
[lsernau/grh-lean, `New/Reduction/OneSidedBound.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean
-/

public section

open Filter Real
open scoped NNReal

namespace TauCeti.OneSidedBound

/-- The aggregate inequality for admissible data bounds the signed prime remainder at its
initial cutoff. The count of sparse places pays for the contribution of the modulus-one
remainder at the larger cutoff via `Parameters.totalRemainder_eq_oneSidedRemainders`. -/
theorem AdmissibleData.primeRemainder_le_of_main_inequality {P : Parameters}
    {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    (hmain : (2 : ℝ) ^ D.e *
        P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ ≤
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 5) :
    primeRemainder P.d P.q₀ x ≤
      (P.q₀.totient : ℝ) * log D.b ^ 6 / (2 : ℝ) ^ D.e +
        |primeRemainder P.d P.q₀ D.x₁| + log D.b * |primeRemainder P.d 1 D.x₁| := by
  have hA : (Finset.univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1).card =
      towerDeg (22 * D.e) := by
    rw [← Fintype.card_subtype, P.card_unitsMap_q₁_fiber]
  have hsize :
      ((Finset.univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1).card : ℝ) ≤
        D.bPlaces.card * log D.b := by
    rw [hA]
    exact D.towerDeg_le
  have hB : 0 < (D.bPlaces.card : ℝ) :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr (towerDeg_pos _)).trans_le D.towerDeg_le)
      (log_nonneg (Nat.one_le_cast.mpr D.b_pos))
  rw [ZMod.card_units_eq_totient, P.totient_q₁, ← hA, Nat.cast_mul,
    mul_comm _ (P.q₀.totient : ℝ)] at hmain
  have ha : 0 < (x : ℝ) * D.b := mul_pos (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.b_pos)
  exact primeRemainder_le_of_two_cutoff_identity ha (by positivity)
    (Nat.cast_nonneg _) hB (Nat.cast_nonneg _) hsize
    (P.totalRemainder_eq_oneSidedRemainders D) hmain

/-- If the main inequality holds on admissible data at all sufficiently large integer cutoffs,
the signed prime remainder has the upper bound `(64 * φ(q₀) + 3) * x ^ (-1/2 + 6ε)` for
any `ε > 0`. The decay needed at the second cutoff is unconditional. -/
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
  obtain ⟨B, hB⟩ := exists_nat_ge (24 / η)
  have hB' : 24 ≤ η * (B : ℝ) := by
    simpa only [mul_comm (B : ℝ)] using (div_le_iff₀ hη).mp hB
  have hd : P.d ≠ 2 := fun h ↦ by simpa [h] using P.d_mod_eight
  have hq : P.q₀.Coprime P.d := (P.coprime_q₁_d 0).coprime_dvd_left (P.q₀_dvd_q₁ 0)
  have hsmall : ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (64 * (P.q₀.totient : ℝ) + 3) * (x : ℝ) ^ (-(1 / 2) + 6 * η) := by
    apply eventually_le_rpow_natCast_of_two_cutoffs (Nat.cast_nonneg _) hB'
      (eventually_abs_primeRemainder_le_log_rpow P.d P.q₀ hd hq B)
      (eventually_abs_primeRemainder_le_log_rpow P.d 1 hd (Nat.coprime_one_left _) B)
    filter_upwards [P.eventually_exists_admissible_data vacuumBound hη hη', hmain] with x hx hD
    obtain ⟨D, _, _, _, _, hx₁, _, hb⟩ := hx
    exact ⟨D.x₁, Nat.cast_pos.mpr D.x₁_pos, log D.b, log_nonneg (Nat.one_le_cast.mpr D.b_pos),
      (2 : ℝ) ^ D.e, hx₁, hb, D.length_mem.1, D.primeRemainder_le_of_main_inequality (hD D)⟩
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with x hx hx₁
  exact hx.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx₁)
      (by linarith [min_le_right (1 / 200 : ℝ) ε])) (by positivity))

/-- The main inequality on admissible data gives a one-sided bound for the signed prime
remainder at all sufficiently large real cutoffs, with arbitrarily small positive exponent
loss. -/
theorem Parameters.eventually_primeRemainder_le_rpow_of_main_inequality (P : Parameters)
    {vacuumBound : ℝ≥0}
    (hmain : ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x,
      (2 : ℝ) ^ D.e *
          P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ ≤
        (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 5)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε) := by
  refine eventually_primeRemainder_le_rpow_iff_natCast.mpr (fun δ hδ ↦ ?_) ε hε
  refine ⟨64 * (P.q₀.totient : ℝ) + 3, ?_⟩
  have hδ' : 6 * (δ / 6) = δ := by ring
  simpa only [hδ'] using
    P.eventually_primeRemainder_natCast_le_of_main_inequality (ε := δ / 6) (by positivity) hmain

end TauCeti.OneSidedBound
