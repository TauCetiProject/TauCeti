/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Bounds

/-!
# Place labels and weights for the two cutoffs

The class-one labels select the long rows of the lift diagrams. The direction order at
any label is a natural number; its cast recovers the real cap in the two-cutoff prime sum.
These are `New.Data.aPlaces` and the weight of `New.Data` in [lsernau/grh-lean,
`New/Reduction/Data/AdmissibleData.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean
-/

public section

open NumberField Real
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The cyclotomic places with class one modulo the base modulus, at which a lift diagram
has a long first row, with `x * D.b` extra height-one columns. -/
def aPlaces : Finset (ZMod (P.q₁ (22 * D.e)))ˣ :=
  Finset.univ.filter fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1

/-- The class-one filter on all cyclotomic labels. -/
theorem aPlaces_def : D.aPlaces =
    Finset.univ.filter (fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1) := (rfl)

/-- Membership in the set of long-row places is the class-one condition. -/
@[simp] theorem mem_aPlaces {τ : (ZMod (P.q₁ (22 * D.e)))ˣ} :
    τ ∈ D.aPlaces ↔ ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 := by
  simp [aPlaces_def]

/-- The jet order at a place: `b` on the sparse set, and the exact quotient `xb / x₁`
elsewhere. -/
def cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁

/-- The two possible orders of a direction in a lift diagram. -/
theorem cutoffWeight_def (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.cutoffWeight τ = (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁) := (rfl)

/-- The cyclotomic order divides every direction weight. -/
theorem order_dvd_cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    P.q₁ (22 * D.e) ∣ D.cutoffWeight τ :=
  (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces) D.x_le_x₁_and_x₁_le_b.1 D.order_mul_dvd_b).1

/-- Every direction weight lies between the smaller cutoff weight and `b`. -/
theorem cutoffWeight_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.cutoffWeight τ ∈ Set.Icc (x * D.b / D.x₁) D.b :=
  (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces) D.x_le_x₁_and_x₁_le_b.1 D.order_mul_dvd_b).2

/-- The natural-number jet order agrees with the real weights in the two-cutoff prime sum. -/
theorem cast_cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (D.cutoffWeight τ : ℝ) =
      if τ ∈ D.bPlaces then (x : ℝ) * D.b / x else (x : ℝ) * D.b / D.x₁ := by
  have hd : D.x₁ ∣ x * D.b := ((dvd_mul_left D.x₁ _).trans D.order_mul_dvd_b).trans
    (dvd_mul_left D.b x)
  by_cases h : τ ∈ D.bPlaces
  · simp [cutoffWeight_def, h, mul_div_cancel_left₀, Nat.cast_ne_zero.mpr D.x_pos.ne']
  · simp [cutoffWeight_def, h, Nat.cast_div hd (Nat.cast_ne_zero.mpr D.x₁_pos.ne')]

/-- The level window gives a lower bound for `log N` in terms of the mean logarithmic
cutoff weight, auxiliary level and host root discriminant. -/
theorem logLevelMin_le_log_N :
    ThetaLift.logLevelMin (2 ^ D.e) (𝔼 τ, log (D.cutoffWeight τ : ℝ))
      ((D.p₀ : ℝ) * D.p₁) (rootDiscr (P.hostField (22 * D.e))) (log D.b) ≤ log (D.N : ℝ) := by
  simpa only [cutoffWeight_def] using D.log_N_mem.1

end TauCeti.OneSidedBound.AdmissibleData
