/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.RatioPairs
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.Ratio

/-!
# The quotient and turn ratios of admissible data

For admissible data, the Weil data `W` and uniformizers `ϖ` of the host field, and indices
`i < j ≤ m`, the **quotient ratio** is `R^quo_{ij}(ϑ) = Λ(μ_j⁰ / μ_i⁰, t; ϑ ^ (j - i))`
(`TauCeti.OneSidedBound.AdmissibleData.quotientRatio`), the ratio product of the quotient pair;
for `i, j < m` the **turn ratio** is `R^turn_{ij}(ϑ) = Λ(μ_{i+1}⁰ μ_{j+1}⁰, t; ϑ ^ (j + 1))`
(`TauCeti.OneSidedBound.AdmissibleData.turnRatio`), the ratio product of the product pair. Both
are ramified ratios (`isRamifiedRatio_quotientRatio`, `isRamifiedRatio_turnRatio`), so they are
nonnegative and `1` at the trivial twist.

## References

[ShortProof], `TauCetiRoadmap/ShortGRH/DeterminantsOfThetaLiftChains/README.md` §1.1 (d), (f).
Adapted from `New.Data.quotientRatio` and `New.Data.isRamifiedRatio_quotientRatio` in
`src/New/Determinant/Chain/Moduli.lean` and from `New.Data.turnRatio` and
`New.Data.isRamifiedRatio_turnRatio` in `src/New/Determinant/AuxiliaryForms/Turns.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

variable (W : WeilData (P.hostCMType (22 * D.e)))
  (ϖ : ∀ v : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))),
    (v.adicCompletion (P.hostField (22 * D.e)))ˣ)

/-- The **quotient ratio** `R^quo_{ij}(ϑ) = Λ(μ_j⁰ / μ_i⁰, t; ϑ ^ (j - i))` for `i < j ≤ m`: the
ratio product of the quotient pair `((υ₁ ^ (-Δ) χ_M) ^ (j - i), t)`, whose character is
`μ_j⁰ / μ_i⁰` (`quotientPair_character_eq_div`). -/
def quotientRatio {i j : ℕ} (hij : i < j) (hj : j ≤ 2 ^ D.e) (ϑ : Twists) : ℝ :=
  (D.quotientPair W (n := j - i) (by omega) (by omega)).ratioProd ϖ (ϑ.toTameCharacter ^ (j - i))

/-- The **turn ratio** `R^turn_{ij}(ϑ) = Λ(μ_{i+1}⁰ μ_{j+1}⁰, t; ϑ ^ (j + 1))` for `i, j < m`: the
ratio product of the product pair `(μ_{i+1}⁰ μ_{j+1}⁰, t)`. -/
def turnRatio {i j : ℕ} (hi : i < 2 ^ D.e) (hj : j < 2 ^ D.e) (ϑ : Twists) : ℝ :=
  (D.productPair W (i := i + 1) (j := j + 1) (by omega) (by omega)).ratioProd ϖ
    (ϑ.toTameCharacter ^ (j + 1))

/-- The value of the quotient ratio at a twist. -/
theorem quotientRatio_apply {i j : ℕ} (hij : i < j) (hj : j ≤ 2 ^ D.e) (ϑ : Twists) :
    D.quotientRatio W ϖ hij hj ϑ = (D.quotientPair W (n := j - i) (by omega) (by omega)).ratioProd ϖ
      (ϑ.toTameCharacter ^ (j - i)) :=
  (rfl)

/-- The value of the turn ratio at a twist. -/
theorem turnRatio_apply {i j : ℕ} (hi : i < 2 ^ D.e) (hj : j < 2 ^ D.e) (ϑ : Twists) :
    D.turnRatio W ϖ hi hj ϑ =
      (D.productPair W (i := i + 1) (j := j + 1) (by omega) (by omega)).ratioProd ϖ
        (ϑ.toTameCharacter ^ (j + 1)) :=
  (rfl)

/-- The quotient ratio `R^quo_{ij}` is a ramified ratio, with the quotient pair of weight
`-(j - i) Δ`. -/
theorem isRamifiedRatio_quotientRatio {i j : ℕ} (hij : i < j) (hj : j ≤ 2 ^ D.e) :
    CriticalPair.IsRamifiedRatio (P.hostCMType (22 * D.e)) D.auxiliaryPrimePlaces
      (5 * 3 ^ D.e') (4 * D.b) ϖ (D.quotientRatio W ϖ hij hj) :=
  CriticalPair.isRamifiedRatio_iff.2
    ⟨_, D.isRamified_quotientPair W _ _, j - i, by omega, by omega,
      D.quotientRatio_apply W ϖ hij hj⟩

/-- The turn ratio `R^turn_{ij}` is a ramified ratio, with the product pair of weight
`-(κ_{i+1} + κ_{j+1})`. -/
theorem isRamifiedRatio_turnRatio {i j : ℕ} (hi : i < 2 ^ D.e) (hj : j < 2 ^ D.e) :
    CriticalPair.IsRamifiedRatio (P.hostCMType (22 * D.e)) D.auxiliaryPrimePlaces
      (5 * 3 ^ D.e') (4 * D.b) ϖ (D.turnRatio W ϖ hi hj) :=
  CriticalPair.isRamifiedRatio_iff.2
    ⟨_, D.isRamified_productPair W _ _ (by omega), j + 1, by omega, by omega,
      D.turnRatio_apply W ϖ hi hj⟩

end TauCeti.OneSidedBound.AdmissibleData
