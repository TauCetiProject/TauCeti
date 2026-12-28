/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AtIntegerCutoffs
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RealCutoff

/-!
# From the aggregate prime-sum inequality to the signed remainder bound

A bound for the total remainder over the cyclotomic places gives a one-sided bound at the
initial cutoff. `AdmissibleData.totalRemainder_eq_primeRemainder` supplies the two-cutoff
decomposition for admissible data. At the larger cutoff, both signed remainders are small by
logarithmic decay. For the integer estimate it suffices to find one admissible datum at each
large cutoff that satisfies the main inequality and the two logarithmic scale comparisons.
Floor interpolation then yields the real estimate used in the nonvanishing criterion.

The decomposition specializes `Parameters.totalRemainder_eq_primeRemainder` with the normalization
of `New.Data.totalRemainder_eq` in `New/Reduction/PrimeSums.lean` of [lsernau/grh-lean][prime-sums]
(revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).

The scalar dictionary below gives names to the two scalar combinations of the main
inequality: the error scale `f * a`, where `f` is the number of cyclotomic place labels
and `a = x * b`, and the total remainder weighted by the chain length `2 ^ e`. These
correspond to quantities of `New.Data` in
`New/Reduction/{PrimeSums,Data/AdmissibleData}.lean` of [lsernau/grh-lean][prime-sums]
(Apache 2.0, Copyright 2026 Anthropic, PBC): the unit of loss
`errorUnit = errorScale * (log b) ^ 3 = f * a * (log b) ^ 3` is ShortProof's `New.Data.errorUnit`,
and `weightedTotalRemainder` is `m * rem` with `m = 2 ^ e`, where `rem` is the total remainder.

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

/-- The main inequality on a datum bounds its total remainder times the chain length
by `f * (x * b) * (log b)^5`, where `f` is the number of cyclotomic place labels. -/
abbrev AdmissibleData.MainInequality {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : Prop :=
  (2 : ℝ) ^ D.e *
      P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ ≤
    (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 5

/-- At order `x * D.b`, the total remainder of admissible data is the sum of the signed
`q₀`-progression difference at `x` and `D.x₁` over the `b`-places and the modulus-one
remainder at `D.x₁` over the class-one places, scaled by the order. -/
theorem AdmissibleData.totalRemainder_eq_primeRemainder {P : Parameters} {vacuumBound : ℝ≥0}
    {x : ℕ} (D : AdmissibleData P vacuumBound x) :
    P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ =
      (x : ℝ) * D.b *
        ((D.bPlaces.card : ℝ) * (primeRemainder P.d P.q₀ x - primeRemainder P.d P.q₀ D.x₁) +
          (D.aPlaces.card : ℝ) * primeRemainder P.d 1 D.x₁) := by
  have hx₁b : D.x₁ ≤ D.b := D.x_le_x₁_and_x₁_le_b.2
  have hcut : ⌊max (x : ℝ) D.x₁⌋₊ ≤ x * D.b := by
    rw [← Nat.cast_max, Nat.floor_natCast]
    exact max_le (Nat.le_mul_of_pos_right _ D.b_pos)
      (hx₁b.trans (Nat.le_mul_of_pos_left _ D.x_pos))
  rw [D.aPlaces_def]
  exact P.totalRemainder_eq_primeRemainder D.bPlaces_class (by positivity)
    (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.x₁_pos) hcut

/-- The error scale `f * a` of the data, where `f` is the number of cyclotomic place
labels and `a = x * b`. The unit of loss per dimension is
`errorScale * (log b) ^ 3`. -/
noncomputable def AdmissibleData.errorScale {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : ℝ :=
  (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b)

/-- The definition of the error scale. -/
theorem AdmissibleData.errorScale_def {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) :
    D.errorScale = (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) :=
  (rfl)

/-- The place count `f` of the error scale is the totient of the cyclotomic level:
`errorScale = φ(q₁ (22e)) * (x * b)`. -/
theorem AdmissibleData.errorScale_eq_totient_mul {P : Parameters} {vacuumBound : ℝ≥0}
    {x : ℕ} (D : AdmissibleData P vacuumBound x) :
    D.errorScale = ((P.q₁ (22 * D.e)).totient : ℝ) * ((x : ℝ) * D.b) := by
  rw [errorScale_def, ZMod.card_units_eq_totient]

/-- The error scale `f * a` is positive: the place count, the length `x` and the weight
`b` are all positive. -/
theorem AdmissibleData.errorScale_pos {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : 0 < D.errorScale := by
  rw [errorScale_def]
  have hc : (0 : ℝ) < Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ := by exact_mod_cast Fintype.card_pos
  exact mul_pos hc (mul_pos (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.b_pos))

/-- The unit of loss `u_E = f * a * (log b) ^ 3` of the data, with `f` the number of
cyclotomic place labels and `a = x * b`. It is the error scale times `(log b) ^ 3`, and
bounds the loss paid per source dimension in the covolume comparison. -/
noncomputable def AdmissibleData.errorUnit {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : ℝ :=
  D.errorScale * log D.b ^ 3

/-- The error unit is the error scale times `(log b) ^ 3`. -/
theorem AdmissibleData.errorUnit_def {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) :
    D.errorUnit = D.errorScale * log D.b ^ 3 :=
  (rfl)

/-- The error unit as `f * a * (log b) ^ 3`, with `f` the totient of the cyclotomic level
and `a = x * b`. -/
theorem AdmissibleData.errorUnit_eq_totient_mul {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) :
    D.errorUnit =
      ((P.q₁ (22 * D.e)).totient : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 3 := by
  rw [errorUnit_def, errorScale_eq_totient_mul]

/-- The error unit is positive: the error scale is positive and `log b ≥ 64 > 0`. -/
theorem AdmissibleData.errorUnit_pos {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : 0 < D.errorUnit := by
  rw [errorUnit_def]
  have hlog : (0 : ℝ) < log D.b := lt_of_lt_of_le (by norm_num) D.sixty_four_le_log_b
  exact mul_pos D.errorScale_pos (pow_pos hlog 3)

/-- The error unit is nonnegative. -/
theorem AdmissibleData.errorUnit_nonneg {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) : 0 ≤ D.errorUnit :=
  D.errorUnit_pos.le

/-- The total remainder weighted by the chain length `2 ^ e`, the left side of
`AdmissibleData.MainInequality`. -/
noncomputable def AdmissibleData.weightedTotalRemainder {P : Parameters}
    {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x) : ℝ :=
  (2 : ℝ) ^ D.e * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁

/-- The definition of the weighted total remainder. -/
theorem AdmissibleData.weightedTotalRemainder_def {P : Parameters} {vacuumBound : ℝ≥0}
    {x : ℕ} (D : AdmissibleData P vacuumBound x) :
    D.weightedTotalRemainder =
      (2 : ℝ) ^ D.e * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b)
        x D.x₁ :=
  (rfl)

/-- The weighted total remainder in terms of the signed prime remainders: the order
`x * b` times the sum of the `q₀`-progression difference over the `b`-places and the
modulus-one remainder over the class-one places, weighted by `2 ^ e`. -/
theorem AdmissibleData.weightedTotalRemainder_eq_primeRemainder {P : Parameters}
    {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x) :
    D.weightedTotalRemainder =
      (2 : ℝ) ^ D.e * ((x : ℝ) * D.b *
        ((D.bPlaces.card : ℝ) * (primeRemainder P.d P.q₀ x -
          primeRemainder P.d P.q₀ D.x₁) +
            (D.aPlaces.card : ℝ) * primeRemainder P.d 1 D.x₁)) := by
  rw [weightedTotalRemainder_def, D.totalRemainder_eq_primeRemainder]

/-- The main inequality in dictionary form: the weighted total remainder is at most
the error scale times `(log b) ^ 5`. -/
theorem AdmissibleData.mainInequality_iff {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) :
    D.MainInequality ↔ D.weightedTotalRemainder ≤ D.errorScale * log D.b ^ 5 :=
  Iff.rfl

/-- The aggregate inequality for admissible data bounds the signed prime remainder at its
initial cutoff. The count of sparse places pays for the contribution of the modulus-one
remainder at the larger cutoff. -/
theorem AdmissibleData.primeRemainder_le_of_mainInequality {P : Parameters}
    {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    (hmain : D.MainInequality) :
    primeRemainder P.d P.q₀ x ≤
      (P.q₀.totient : ℝ) * log D.b ^ 6 / (2 : ℝ) ^ D.e +
        |primeRemainder P.d P.q₀ D.x₁| + log D.b * |primeRemainder P.d 1 D.x₁| := by
  have hsize : (D.aPlaces.card : ℝ) ≤ D.bPlaces.card * log D.b := by
    rw [D.card_aPlaces]
    exact D.towerDeg_le
  exact P.primeRemainder_le_of_totalRemainder_bound
    (mul_pos (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.b_pos))
    (by positivity) (by simpa only [D.aPlaces_def] using hsize)
    (by simpa only [D.aPlaces_def] using D.totalRemainder_eq_primeRemainder) hmain

/-- One suitable datum at each large integer cutoff suffices for the signed prime remainder
bound. The second cutoff must grow fast enough to use the logarithmic decay there, and the
large weight must have `log b ≤ x^ε + 1`. The vacuum bound can vary with the datum. -/
theorem Parameters.eventually_primeRemainder_natCast_le_of_eventually_exists_mainInequality
    (P : Parameters) {ε : ℝ}
    (hmain : ∀ᶠ x : ℕ in atTop, ∃ (vacuumBound : ℝ≥0) (D : AdmissibleData P vacuumBound x),
      (x : ℝ) ^ (ε / 6) - 1 ≤ log D.x₁ ∧ log D.b ≤ (x : ℝ) ^ ε + 1 ∧ D.MainInequality) :
    ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (64 * (P.q₀.totient : ℝ) + 3) * (x : ℝ) ^ (-(1 / 2) + 6 * ε) := by
  have hε : 0 < ε := by
    obtain ⟨x, _, D, _, hb, _⟩ := hmain.exists
    by_contra! h
    have hpow := rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr D.x_pos) h
    rw [rpow_zero] at hpow
    linarith [D.sixty_four_le_log_b]
  obtain ⟨B, hB⟩ := exists_nat_ge (24 / ε)
  have hB' : 24 ≤ ε * (B : ℝ) := by
    simpa only [mul_comm (B : ℝ)] using (div_le_iff₀ hε).mp hB
  have hd : P.d ≠ 2 := ((by norm_num : 2 < 64).trans P.sixty_four_lt_d).ne'
  have hq : P.q₀.Coprime P.d := (P.coprime_q₁_d 0).coprime_dvd_left (P.q₀_dvd_q₁ 0)
  apply P.eventually_primeRemainder_natCast_le_of_totalRemainder_bound hB'
    (eventually_abs_primeRemainder_le_log_rpow P.d P.q₀ hd hq B)
    (eventually_abs_primeRemainder_le_log_rpow P.d 1 hd (Nat.coprime_one_left _) B)
  filter_upwards [hmain] with x hx
  obtain ⟨_, D, hx₁, hb, hD⟩ := hx
  refine ⟨22 * D.e, D.x₁, D.b, 2 ^ D.e, D.bPlaces,
    D.x_le_x₁_and_x₁_le_b.2.trans (Nat.le_mul_of_pos_left _ D.x_pos), hx₁, hb, ?_,
    D.bPlaces_class, ?_, ?_⟩
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.1
  · rw [← D.aPlaces_def, D.card_aPlaces]
    exact D.towerDeg_le
  · simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] using hD

/-- If suitably scaled witnesses of the main inequality are available for each sufficiently
small positive exponent loss, the bound on the signed remainder holds at real cutoffs and
with any positive exponent loss. Neither the witnesses nor their vacuum bounds have to be
uniform in the exponent loss. -/
theorem Parameters.eventually_primeRemainder_le_rpow_of_eventually_exists_mainInequality
    (P : Parameters)
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 100),
      ∀ᶠ x : ℕ in atTop, ∃ (vacuumBound : ℝ≥0) (D : AdmissibleData P vacuumBound x),
        (x : ℝ) ^ (ε / 6) - 1 ≤ log D.x₁ ∧ log D.b ≤ (x : ℝ) ^ ε + 1 ∧ D.MainInequality)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε) :=
  eventually_primeRemainder_le_rpow P.d P.q₀
    (fun η hη hη' ↦ P.eventually_primeRemainder_natCast_le_of_eventually_exists_mainInequality
      (hmain η ⟨hη, hη'⟩)) hε

/-- The scale construction supplies witnesses when the inequality holds on all data. -/
private theorem Parameters.eventually_exists_mainInequality_of_forall (P : Parameters)
    {vacuumBound : ℝ≥0} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hmain : ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x, D.MainInequality) :
    ∀ᶠ x : ℕ in atTop, ∃ (bound : ℝ≥0) (D : AdmissibleData P bound x),
      (x : ℝ) ^ (ε / 6) - 1 ≤ log D.x₁ ∧ log D.b ≤ (x : ℝ) ^ ε + 1 ∧ D.MainInequality := by
  filter_upwards [P.eventually_exists_admissible_data vacuumBound hε.1 hε.2, hmain] with x hx hD
  obtain ⟨D, _, _, _, _, hx₁, _, hb⟩ := hx
  exact ⟨vacuumBound, D, hx₁, hb, hD D⟩

/-- If the main inequality holds on all admissible data at sufficiently large integer cutoffs,
then the signed prime remainder satisfies the integer power bound for any `ε > 0`. -/
theorem Parameters.eventually_primeRemainder_natCast_le_of_mainInequality (P : Parameters)
    {vacuumBound : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hmain : ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x, D.MainInequality) :
    ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (64 * (P.q₀.totient : ℝ) + 3) * (x : ℝ) ^ (-(1 / 2) + 6 * ε) := by
  let η := min (1 / 200) ε
  have hη : η ∈ Set.Ioo (0 : ℝ) (1 / 100) :=
    ⟨lt_min (by norm_num) hε, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hsmall := P.eventually_primeRemainder_natCast_le_of_eventually_exists_mainInequality
    (P.eventually_exists_mainInequality_of_forall hη hmain)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with x hx hx₁
  exact hx.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx₁)
      (by linarith [min_le_right (1 / 200 : ℝ) ε])) (by positivity))

/-- The main inequality on all admissible data gives a one-sided bound for the signed prime
remainder at all sufficiently large real cutoffs, with arbitrarily small positive exponent
loss. -/
theorem Parameters.eventually_primeRemainder_le_rpow_of_mainInequality (P : Parameters)
    {vacuumBound : ℝ≥0}
    (hmain : ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x, D.MainInequality)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε) :=
  P.eventually_primeRemainder_le_rpow_of_eventually_exists_mainInequality
    (fun _ hη ↦ P.eventually_exists_mainInequality_of_forall hη hmain) ε hε

end TauCeti.OneSidedBound
