/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.FromMainInequality
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.MainAmount.Admissible

/-!
# The scalar dictionary for admissible data

The estimates for admissible data are stated in terms of two scalar combinations:
the error scale `f * a`, where `f` is the number of cyclotomic place labels and
`a = x * b`, and the total remainder weighted by the chain length `2 ^ e`. This file
gives both combinations names, identifies the place count `f` with the totient of
the cyclotomic level, restates the main inequality and the main amount in these
terms, and identifies the quadratic character of the jet scale with the Legendre
twist of the trivial character.

The names and normalizations are those of `New.Data` in
`New/Reduction/{PrimeSums,Data/AdmissibleData}.lean` of [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC), where the error scale is
`errorUnit = f * a * (log b) ^ 3` and the main amount is `m * k * directionAmount`
with `m = 2 ^ e`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Real
open scoped NNReal

namespace TauCeti.OneSidedBound

namespace Parameters

variable (P : Parameters)

/-- The quadratic character of the jet scale is the Legendre twist of the trivial
character at level `1`: the character packaging of `jetLogCorrection` agrees with
the twist packaging at every integer argument. -/
theorem legendreTwist_one_apply (n : ℤ) :
    ((1 : DirichletCharacter ℂ 1).legendreTwist P.d) n =
      ((quadraticChar (ZMod P.d)).ringHomComp (Int.castRingHom ℂ)) n := by
  have hsym : ((quadraticChar (ZMod P.d)).ringHomComp (Int.castRingHom ℂ)) n =
      legendreSym P.d n := by
    simp [legendreSym, MulChar.ringHomComp_apply]
  rw [DirichletCharacter.legendreTwist_apply, hsym]; simp

end Parameters

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The error scale `f * a` of the data, where `f` is the number of cyclotomic place
labels and `a = x * b`. The unit of loss per dimension is
`errorScale * (log b) ^ 3`. -/
noncomputable abbrev errorScale : ℝ :=
  (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b)

/-- The definition of the error scale. -/
theorem errorScale_def :
    D.errorScale = (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) :=
  (rfl)

/-- The place count `f` of the error scale is the totient of the cyclotomic level:
`errorScale = φ(q₁ (22e)) * (x * b)`. -/
theorem errorScale_eq_totient_mul :
    D.errorScale = ((P.q₁ (22 * D.e)).totient : ℝ) * ((x : ℝ) * D.b) := by
  rw [errorScale_def, ZMod.card_units_eq_totient]

/-- The total remainder weighted by the chain length `2 ^ e`, the left side of
`AdmissibleData.MainInequality`. -/
noncomputable abbrev weightedTotalRemainder : ℝ :=
  (2 : ℝ) ^ D.e * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b) x D.x₁

/-- The definition of the weighted total remainder. -/
theorem weightedTotalRemainder_def :
    D.weightedTotalRemainder =
      (2 : ℝ) ^ D.e * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x : ℝ) * D.b)
        x D.x₁ :=
  (rfl)

/-- The weighted total remainder in terms of the signed prime remainders: the order
`x * b` times the sum of the `q₀`-progression difference over the `b`-places and the
modulus-one remainder over the class-one places, weighted by `2 ^ e`. -/
theorem weightedTotalRemainder_eq_primeRemainder :
    D.weightedTotalRemainder =
      (2 : ℝ) ^ D.e * ((x : ℝ) * D.b *
        ((D.bPlaces.card : ℝ) * (primeRemainder P.d P.q₀ x -
          primeRemainder P.d P.q₀ D.x₁) +
            (D.aPlaces.card : ℝ) * primeRemainder P.d 1 D.x₁)) := by
  rw [weightedTotalRemainder_def, D.totalRemainder_eq_primeRemainder]

/-- The main inequality in dictionary form: the weighted total remainder is at most
the error scale times `(log b) ^ 5`. -/
theorem mainInequality_iff :
    D.MainInequality ↔ D.weightedTotalRemainder ≤ D.errorScale * log D.b ^ 5 :=
  Iff.rfl

/-- The main amount in transported sum form: the chain length `2 ^ e` times the rank
factor `3 ^ e' + 1 - 2 ^ e` times the sum over all cyclotomic place labels of the
jet sizes less the prime sums. -/
theorem mainAmount_eq_sum :
    D.mainAmount = (2 : ℝ) ^ D.e * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) *
      ∑ τ, (jetSize (log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e))))
        (D.cutoffWeight τ) - P.primeSum D (D.cutoffWeight τ) τ) := by
  rw [mainAmount_def, directionAmount_def]

end AdmissibleData

end TauCeti.OneSidedBound
