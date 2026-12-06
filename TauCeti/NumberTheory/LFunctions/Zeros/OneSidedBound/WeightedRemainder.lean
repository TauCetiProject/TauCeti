/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality

/-!
# The weighted prime remainder of admissible data

The covolume comparison bounds the sum of the excesses over the logarithmic main term,
multiplied by the chain length. The two-cutoff remainder identity turns this into an
upper bound for the signed prime remainder at the short cutoff.

The normalization and cutoff estimate are those of `New.star_inequality` and
`New.Data.primeRemainder_le` in `New/Reduction/MainInequality.lean` and
`New/Reduction/OneSidedBound.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Real (log)

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ}

/-- The sum of the excesses over the logarithmic main term at the base-class-one places,
computed at order `x * b` and multiplied by the chain length. -/
noncomputable def weightedRemainder (D : AdmissibleData P vacuumBound x) : ℝ :=
  (2 : ℝ) ^ D.e * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) (x * D.b) x D.x₁

/-- The weighted remainder is the product of the dyadic chain length and the total remainder
at the two cutoffs of the datum. -/
theorem weightedRemainder_def (D : AdmissibleData P vacuumBound x) :
    D.weightedRemainder =
      (2 : ℝ) ^ D.e * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) (x * D.b) x D.x₁ := (rfl)

/-- A bound on the weighted remainder gives an upper bound at the short cutoff `x`, with
errors given by the absolute remainders at `x₁` for moduli `q₀` and `1`. -/
theorem primeRemainder_le_of_weightedRemainder_le (D : AdmissibleData P vacuumBound x)
    (h : D.weightedRemainder ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * (x * D.b : ℝ) *
      log (D.b : ℝ) ^ 5) :
    primeRemainder P.d P.q₀ x ≤ P.q₀.totient * log (D.b : ℝ) ^ 6 / (2 : ℝ) ^ D.e +
      |primeRemainder P.d P.q₀ D.x₁| + log (D.b : ℝ) * |primeRemainder P.d 1 D.x₁| := by
  have hdiv : D.x₁ ∣ x * D.b :=
    ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).trans (dvd_mul_left D.b x)
  have hcut : max x D.x₁ ≤ x * D.b :=
    max_le (Nat.le_mul_of_pos_right _ D.b_pos) (Nat.le_of_dvd (Nat.mul_pos D.x_pos D.b_pos) hdiv)
  have hfloor : ⌊max (x : ℝ) (D.x₁ : ℝ)⌋₊ ≤ x * D.b := by
    rwa [← Nat.cast_max, Nat.floor_natCast]
  have hsize : ((Finset.univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1).card : ℝ)
      ≤ D.bPlaces.card * log D.b := by
    rw [← Fintype.card_subtype, P.card_unitsMap_q₁_fiber]
    exact D.towerDeg_le
  rw [D.weightedRemainder_def] at h
  exact P.primeRemainder_le_of_totalRemainder_bound D.bPlaces_class
    (mul_pos (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.b_pos))
    (Nat.cast_pos.mpr D.x_pos) (Nat.cast_pos.mpr D.x₁_pos) hfloor (by positivity) hsize h

end TauCeti.OneSidedBound.AdmissibleData
