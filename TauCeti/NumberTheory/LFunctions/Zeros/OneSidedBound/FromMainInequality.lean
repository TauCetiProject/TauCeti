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
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RealCutoffs

/-!
# From the aggregate prime-sum inequality to the signed remainder bound

A bound for the total remainder over the cyclotomic places gives a one-sided bound at the
initial cutoff. The two signed remainders at the larger cutoff are small by logarithmic
decay. Choosing admissible data with the prescribed growth of the cutoffs yields the integer
estimate, and floor interpolation then yields the real estimate used in the nonvanishing
criterion. Proving the inequality for every admissible datum is sufficient but not necessary:
for each sufficiently small exponent loss, one datum at each large cutoff suffices, provided
its two larger scales meet the growth bounds.

This deduction corresponds to `New.Data.primeRemainder_le`,
`New.eventually_primeRemainder_natCast_le` and `New.eventually_primeRemainder_le_rpow` in
[lsernau/grh-lean, `New/Reduction/OneSidedBound.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean
-/

public section

open Filter Real
open scoped NNReal

namespace TauCeti.OneSidedBound

/-- The main inequality on a datum bounds its total remainder times the chain length
by `f * (x * b) * (log b)^5`, where `f` is the number of cyclotomic place labels. -/
def AdmissibleData.MainInequality {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : Prop :=
  (2 : ℝ) ^ D.e *
      P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ ≤
    (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 5

/-- The main inequality in terms of the aggregate prime sum at the two cutoffs. -/
theorem AdmissibleData.mainInequality_iff {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) :
    D.MainInequality ↔ (2 : ℝ) ^ D.e *
        P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ ≤
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 5 :=
  (Iff.rfl)

/-- The aggregate inequality for admissible data bounds the signed prime remainder at its
initial cutoff. The count of sparse places pays for the contribution of the modulus-one
remainder at the larger cutoff. -/
theorem AdmissibleData.primeRemainder_le_of_main_inequality {P : Parameters}
    {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    (hmain : D.MainInequality) :
    primeRemainder P.d P.q₀ x ≤
      (P.q₀.totient : ℝ) * log D.b ^ 6 / (2 : ℝ) ^ D.e +
        |primeRemainder P.d P.q₀ D.x₁| + log D.b * |primeRemainder P.d 1 D.x₁| := by
  have hx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have h₁b : D.x₁ ≤ D.b := (Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b
  have hcut : ⌊max (x : ℝ) D.x₁⌋₊ ≤ x * D.b := by
    rw [max_eq_right (Nat.cast_le.mpr hx₁), Nat.floor_natCast]
    exact h₁b.trans (Nat.le_mul_of_pos_left _ D.x_pos)
  have hsize :
      ((Finset.univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1).card : ℝ) ≤
        D.bPlaces.card * log D.b := by
    rw [← Fintype.card_subtype, P.card_unitsMap_q₁_fiber]
    exact D.towerDeg_le
  exact P.primeRemainder_le_of_totalRemainder_bound D.bPlaces_class
    (mul_pos (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.b_pos))
    (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.x₁_pos) hcut (by positivity) hsize
    (D.mainInequality_iff.mp hmain)

/-- One suitable datum at each large integer cutoff suffices for the signed prime remainder
bound. The second cutoff must grow fast enough to use the logarithmic decay there, and the
large weight must have `log b ≤ x^ε + 1`. The vacuum bound can vary with the datum. -/
theorem Parameters.eventually_primeRemainder_natCast_le_of_eventually_exists_main_inequality
    (P : Parameters) {ε : ℝ}
    (hmain : ∀ᶠ x : ℕ in atTop, ∃ (vacuumBound : ℝ≥0) (D : AdmissibleData P vacuumBound x),
      (x : ℝ) ^ (ε / 6) - 1 ≤ log D.x₁ ∧ log D.b ≤ (x : ℝ) ^ ε + 1 ∧ D.MainInequality) :
    ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (64 * (P.q₀.totient : ℝ) + 3) * (x : ℝ) ^ (-(1 / 2) + 6 * ε) := by
  have hε : 0 < ε := by
    obtain ⟨x, hx, bound, D, _, hb, _⟩ := ((eventually_ge_atTop (1 : ℕ)).and hmain).exists
    have hlo : 64 ≤ log (D.b : ℝ) := (le_max_left _ _).trans
      ((P.max_le_constantBound bound).trans (P.constantBound_le_log bound D.constant_le))
    by_contra! h
    have hpow := rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx) h
    rw [rpow_zero] at hpow
    linarith
  obtain ⟨B, hB⟩ := exists_nat_ge (24 / ε)
  have hB' : 24 ≤ ε * (B : ℝ) := by
    simpa only [mul_comm (B : ℝ)] using (div_le_iff₀ hε).mp hB
  have hd : P.d ≠ 2 := fun h ↦ by simpa [h] using P.d_mod_eight
  have hq : P.q₀.Coprime P.d := (P.coprime_q₁_d 0).coprime_dvd_left (P.q₀_dvd_q₁ 0)
  apply eventually_le_rpow_natCast_of_two_cutoffs (Nat.cast_nonneg _) hB'
    (eventually_abs_primeRemainder_le_log_rpow P.d P.q₀ hd hq B)
    (eventually_abs_primeRemainder_le_log_rpow P.d 1 hd (Nat.coprime_one_left _) B)
  filter_upwards [hmain] with x hx
  obtain ⟨_, D, hx₁, hb, hD⟩ := hx
  exact ⟨D.x₁, Nat.cast_pos.mpr D.x₁_pos, log D.b, log_nonneg (Nat.one_le_cast.mpr D.b_pos),
    (2 : ℝ) ^ D.e, hx₁, hb, D.length_mem.1, D.primeRemainder_le_of_main_inequality hD⟩

/-- If the main inequality holds on all admissible data at sufficiently large integer cutoffs,
then the signed prime remainder satisfies the integer power bound for any `ε > 0`. -/
theorem Parameters.eventually_primeRemainder_natCast_le_of_main_inequality (P : Parameters)
    {vacuumBound : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hmain : ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x, D.MainInequality) :
    ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (64 * (P.q₀.totient : ℝ) + 3) * (x : ℝ) ^ (-(1 / 2) + 6 * ε) := by
  let η := min (1 / 200) ε
  have hη : 0 < η := lt_min (by norm_num) hε
  have hη' : η < 1 / 100 := (min_le_left _ _).trans_lt (by norm_num)
  have hex : ∀ᶠ x : ℕ in atTop, ∃ (bound : ℝ≥0) (D : AdmissibleData P bound x),
      (x : ℝ) ^ (η / 6) - 1 ≤ log D.x₁ ∧ log D.b ≤ (x : ℝ) ^ η + 1 ∧ D.MainInequality := by
    filter_upwards [P.eventually_exists_admissible_data vacuumBound hη hη', hmain] with x hx hD
    obtain ⟨D, _, _, _, _, hx₁, _, hb⟩ := hx
    exact ⟨vacuumBound, D, hx₁, hb, hD D⟩
  have hsmall := P.eventually_primeRemainder_natCast_le_of_eventually_exists_main_inequality hex
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with x hx hx₁
  exact hx.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx₁)
      (by linarith [min_le_right (1 / 200 : ℝ) ε])) (by positivity))

/-- The main inequality on admissible data gives a one-sided bound for the signed prime
remainder at all sufficiently large real cutoffs, with arbitrarily small positive exponent
loss. -/
theorem Parameters.eventually_primeRemainder_le_rpow_of_main_inequality (P : Parameters)
    {vacuumBound : ℝ≥0}
    (hmain : ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x, D.MainInequality)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε) := by
  refine eventually_primeRemainder_le_rpow_iff_natCast.mpr (fun δ hδ ↦ ?_) ε hε
  refine ⟨64 * (P.q₀.totient : ℝ) + 3, ?_⟩
  have hδ' : 6 * (δ / 6) = δ := by ring
  simpa only [hδ'] using
    P.eventually_primeRemainder_natCast_le_of_main_inequality (ε := δ / 6) (by positivity) hmain

/-- If suitably scaled witnesses of the main inequality are available for each sufficiently
small positive exponent loss, the bound on the signed remainder holds at real cutoffs and
with any positive exponent loss. Neither the witnesses nor their vacuum bounds have to be
uniform in the exponent loss. -/
theorem Parameters.eventually_primeRemainder_le_rpow_of_eventually_exists_main_inequality
    (P : Parameters)
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 100),
      ∀ᶠ x : ℕ in atTop, ∃ (vacuumBound : ℝ≥0) (D : AdmissibleData P vacuumBound x),
        (x : ℝ) ^ (ε / 6) - 1 ≤ log D.x₁ ∧ log D.b ≤ (x : ℝ) ^ ε + 1 ∧ D.MainInequality)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε) := by
  refine eventually_primeRemainder_le_rpow_iff_natCast.mpr (fun δ hδ ↦ ?_) ε hε
  let η := min (1 / 200) (δ / 6)
  have hη : η ∈ Set.Ioo (0 : ℝ) (1 / 100) :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨64 * (P.q₀.totient : ℝ) + 3, ?_⟩
  filter_upwards [P.eventually_primeRemainder_natCast_le_of_eventually_exists_main_inequality
    (hmain η hη), eventually_ge_atTop (1 : ℕ)] with x hx hx₁
  exact hx.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hx₁) (by linarith [min_le_right (1 / 200 : ℝ) (δ / 6)])) (by positivity))

end TauCeti.OneSidedBound
