/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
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

/-- The number of long-row places equals the degree of the tower. -/
theorem card_aPlaces : D.aPlaces.card = towerDeg (22 * D.e) := by
  rw [D.aPlaces_def, ← Fintype.card_subtype, P.card_unitsMap_q₁_fiber]

/-- The jet order at a place: `b` on the sparse set, and the exact quotient `xb / x₁`
elsewhere. -/
def cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁

/-- The two possible orders of a direction in a lift diagram. -/
theorem cutoffWeight_def (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.cutoffWeight τ = (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁) := (rfl)

/-- The direction weights as a function: `b` on the sparse places and `xb/x₁` elsewhere. -/
theorem cutoffWeight_eq_ite :
    D.cutoffWeight = fun τ ↦ if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁ :=
  funext D.cutoffWeight_def

/-- The cyclotomic order divides every direction weight. -/
theorem order_dvd_cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    P.q₁ (22 * D.e) ∣ D.cutoffWeight τ :=
  (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces) D.x_le_x₁_and_x₁_le_b.1 D.order_mul_dvd_b).1

/-- Every direction weight lies between the smaller cutoff weight and `b`. -/
theorem cutoffWeight_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.cutoffWeight τ ∈ Set.Icc (x * D.b / D.x₁) D.b :=
  (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces) D.x_le_x₁_and_x₁_le_b.1 D.order_mul_dvd_b).2

/-- The target rank `r = 3 ^ e'` is at most every cutoff weight: the cutoff weights are at least
`x b / x₁ ≥ x₁ ≥ x ^ 6`, and `r ≤ 3 x ^ 5` with `x ≥ log b ≥ 64`. -/
theorem rank_le_cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : 3 ^ D.e' ≤ D.cutoffWeight τ := by
  have hx64 : 64 ≤ x := by exact_mod_cast D.sixty_four_le_log_b.trans D.log_b_le_cutoff
  have hx₁ : x ^ 6 ≤ D.x₁ := D.pow_x_le_x₁_of_le (by decide)
  have hb : D.x₁ ^ 2 ≤ D.b := D.pow_x₁_le_b_of_le (by decide)
  have hdiv : D.x₁ ≤ x * D.b / D.x₁ := by
    rw [Nat.le_div_iff_mul_le D.x₁_pos]
    calc D.x₁ * D.x₁ = D.x₁ ^ 2 := (sq _).symm
      _ ≤ D.b := hb
      _ ≤ x * D.b := Nat.le_mul_of_pos_left _ D.x_pos
  calc 3 ^ D.e' ≤ 3 * x ^ 5 := D.rank_mem.2
    _ ≤ x * x ^ 5 := Nat.mul_le_mul_right _ (by omega)
    _ = x ^ 6 := by ring
    _ ≤ D.x₁ := hx₁
    _ ≤ x * D.b / D.x₁ := hdiv
    _ ≤ D.cutoffWeight τ := (D.cutoffWeight_mem_Icc τ).1

/-- Every direction weight is at least `1`. -/
theorem one_le_cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : 1 ≤ D.cutoffWeight τ :=
  (Nat.div_pos (D.x_le_x₁_and_x₁_le_b.2.trans (Nat.le_mul_of_pos_left _ D.x_pos))
    D.x₁_pos).trans_le (D.cutoffWeight_mem_Icc τ).1

/-- The natural-number jet order agrees with the real weights in the two-cutoff prime sum. -/
theorem cast_cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (D.cutoffWeight τ : ℝ) =
      if τ ∈ D.bPlaces then (x : ℝ) * D.b / x else (x : ℝ) * D.b / D.x₁ := by
  simpa only [D.cutoffWeight_def, Nat.cast_mul] using
    (cast_twoCutoffWeight (K := ℝ) (τ ∈ D.bPlaces) D.x_pos D.x₁_dvd_mul_b)

/-- The real cap is between the full order divided by the second cutoff and the full order. -/
theorem cast_cutoffWeight_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (D.cutoffWeight τ : ℝ) ∈ Set.Icc ((x * D.b : ℕ) / (D.x₁ : ℝ)) (x * D.b : ℕ) := by
  have h := D.cutoffWeight_mem_Icc τ
  refine ⟨?_, Nat.cast_le.mpr (h.2.trans (Nat.le_mul_of_pos_left _ D.x_pos))⟩
  rw [← Nat.cast_div_charZero D.x₁_dvd_mul_b]
  exact Nat.cast_le.mpr h.1

/-- Multiplying any direction weight by the second cutoff covers the full order `xb`. -/
theorem cast_mul_b_le_x₁_mul_cutoffWeight (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    ((x * D.b : ℕ) : ℝ) ≤ D.x₁ * D.cutoffWeight τ := by
  rw [mul_comm (D.x₁ : ℝ)]
  exact (div_le_iff₀ (Nat.cast_pos.mpr D.x₁_pos)).mp (D.cast_cutoffWeight_mem_Icc τ).1

/-- The level window gives a lower bound for `log N` in terms of the mean logarithmic
cutoff weight, auxiliary level and host root discriminant. -/
theorem logLevelMin_le_log_N :
    ThetaLift.logLevelMin (2 ^ D.e) (𝔼 τ, log (D.cutoffWeight τ : ℝ))
      ((D.p₀ : ℝ) * D.p₁) (rootDiscr (P.hostField (22 * D.e))) (log D.b) ≤ log (D.N : ℝ) := by
  simpa only [cutoffWeight_def] using D.log_N_mem.1

end TauCeti.OneSidedBound.AdmissibleData
