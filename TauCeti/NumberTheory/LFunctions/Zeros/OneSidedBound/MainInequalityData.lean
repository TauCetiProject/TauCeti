/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder

/-!
# Admissible witnesses for the main inequality

The main inequality bounds the product of the lift count and the total remainder. For the
asymptotic reduction it suffices to find one datum at each large cutoff satisfying this
inequality and the two scale bounds. The lower exponent for the second cutoff and the
upper exponent for `log b` need not be coupled.
-/

public section

open Filter Real
open scoped NNReal

namespace TauCeti.OneSidedBound

/-- At each sufficiently large integer `x`, there is an admissible datum satisfying the main
inequality `m * rem ≤ f * (x * b) * (log b)^5`, with `x^η - 1 ≤ log x₁` and
`log b ≤ x^ε + 1`. Here `m` is the lift count and `f` the number of cyclotomic place labels.
The vacuum bound may be chosen separately for each datum. -/
def Parameters.HasMainInequalityData (P : Parameters) (ε η : ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∃ (vacuumBound : ℝ≥0) (D : AdmissibleData P vacuumBound x),
    (x : ℝ) ^ η - 1 ≤ log D.x₁ ∧ log D.b ≤ (x : ℝ) ^ ε + 1 ∧
      (2 : ℝ) ^ D.e * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ ≤
        (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 5

/-- The witness condition in terms of the two logarithmic bounds and the total remainder. -/
theorem Parameters.hasMainInequalityData_iff (P : Parameters) (ε η : ℝ) :
    P.HasMainInequalityData ε η ↔
      ∀ᶠ x : ℕ in atTop, ∃ (vacuumBound : ℝ≥0) (D : AdmissibleData P vacuumBound x),
        (x : ℝ) ^ η - 1 ≤ log D.x₁ ∧ log D.b ≤ (x : ℝ) ^ ε + 1 ∧
          (2 : ℝ) ^ D.e * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁ ≤
            (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 5 :=
  (Iff.rfl)

end TauCeti.OneSidedBound
