/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.NeronLattice
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.Periods.Global
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GlobalExistence
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# The global period of an elliptic curve over `ℚ`

For an elliptic curve `E` over `ℚ` there are three descriptions of the period entering the
Birch–Swinnerton-Dyer quotient:

* the global period `Ω(E/ℚ)` of a number field (`WeierstrassCurve.globalPeriod`), the local period
  at the unique infinite place corrected by the twelfth root of `|Δ_E| / N(𝔇_{E/ℚ})`, where
  `𝔇_{E/ℚ}` is the minimal discriminant ideal over `𝓞 ℚ`;
* the real period `2 ∫ dx / √Ψ₂Sq(x)` of a global minimal equation over `ℤ`
  (`WeierstrassCurve.minimalRealPeriod`), the LMFDB `real_period`;
* the number of real components times the least positive real period of the Néron lattice
  `Λ_E` (`WeierstrassCurve.neronLattice`), the period lattice of a global minimal equation.

This file shows that all three agree. The first is defined through the ring of integers `𝓞 ℚ` and
the other two through `ℤ`; integrality over the two rings agrees, since `ℤ → 𝓞 ℚ` is bijective
(`WeierstrassCurve.isIntegral_iff_of_surjective`). For an integral equation the global period is
at least the product of the local periods (`WeierstrassCurve.prod_localPeriod_le_globalPeriod`),
which over `ℚ` is the real period of the equation; for a global minimal equation over `𝓞 ℚ` it is
equal to it. Comparing a global minimal equation over `ℤ` with one over `𝓞 ℚ` through the
maximality of the real period among integral equations
(`WeierstrassCurve.realPeriod_baseChange_le_minimalRealPeriod`) gives the identity
`Ω(E/ℚ) = Ω_E`.

## Main results

* `WeierstrassCurve.globalPeriod_eq_minimalRealPeriod`: over `ℚ` the global period is the real
  period of a global minimal equation.
* `WeierstrassCurve.minimalRealPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod`: that
  real period is the number of real components times the least positive real period of the Néron
  lattice.
* `WeierstrassCurve.globalPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod`: hence so is
  the global period.

## References

* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press,
  1997: the real period of a curve over `ℚ` from a minimal equation, as the number of real
  components times the least positive real period.
* The LMFDB Collaboration, *The L-functions and modular forms database*, https://www.lmfdb.org:
  the real period of an elliptic curve over `ℚ` and the global period over a number field.
-/

public section

open NumberField

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **Over `ℚ` the global period is the real period of a global minimal equation**:
`Ω(E/ℚ) = Ω_E`, the LMFDB `real_period` of `E`. -/
theorem globalPeriod_eq_minimalRealPeriod : E.globalPeriod = E.minimalRealPeriod := by
  refine le_antisymm ?_ ?_
  · -- A global minimal equation over `𝓞 ℚ` has global period its real period, and it is integral
    -- over `ℤ`, so that real period is at most `Ω_E`.
    obtain ⟨C, hC⟩ := exists_isGlobalMinimal_smul (𝓞 ℚ) E
    have : IsIntegral ℤ (C • E) :=
      (isIntegral_iff_of_surjective
        Rat.algebraMap_int_ringOfIntegers_bijective.surjective _).mpr hC.isIntegral
    rw [← globalPeriod_smul E C, globalPeriod_eq_prod_of_isGlobalMinimal _ hC,
      ← VariableChange.minimalRealPeriod_smul C E]
    simpa using realPeriod_baseChange_le_minimalRealPeriod (C • E)
  · -- A global minimal equation over `ℤ` has real period `Ω_E`, and it is integral over `𝓞 ℚ`, so
    -- its global period is at least that real period.
    obtain ⟨D, hD⟩ := exists_isGlobalMinimal_smul ℤ E
    have : IsIntegral (𝓞 ℚ) (D • E) :=
      (isIntegral_iff_of_surjective
        Rat.algebraMap_int_ringOfIntegers_bijective.surjective _).mp hD.isIntegral
    rw [← VariableChange.minimalRealPeriod_smul D E, hD.minimalRealPeriod_eq,
      ← globalPeriod_smul E D]
    simpa using prod_localPeriod_le_globalPeriod (D • E)

/-- **The real period of an elliptic curve over `ℚ` from its Néron lattice**: `Ω_E` is the number
of real components of `E` (`2` if `Δ_E > 0` and `1` otherwise) times the least positive real
period of the Néron lattice `Λ_E`. -/
theorem minimalRealPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod :
    E.minimalRealPeriod =
      (E.baseChange ℝ).realComponentCount * E.neronLattice.leastPositiveRealPeriod := by
  obtain ⟨D, hD⟩ := exists_smul_eq_reducedMinimalModel E
  -- The reduced minimal model is `D • E`, and a change of variables does not change the sign of
  -- the discriminant.
  have hcount : ((reducedMinimalModel E).baseChange ℝ).realComponentCount =
      (E.baseChange ℝ).realComponentCount := by
    rw [← hD, baseChange, baseChange, ← map_variableChange, realComponentCount_variableChange]
  rw [minimalRealPeriod_def, realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod, hcount,
    neronLattice_eq_periodLattice_map_map]
  -- `rw [baseChange]` is not possible here: `periodLattice` also depends on the `IsElliptic`
  -- instance.
  simp only [baseChange]

/-- **Over `ℚ` the global period from the Néron lattice**: `Ω(E/ℚ)` is the number of real
components of `E` times the least positive real period of the Néron lattice `Λ_E`. -/
theorem globalPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod :
    E.globalPeriod =
      (E.baseChange ℝ).realComponentCount * E.neronLattice.leastPositiveRealPeriod := by
  rw [globalPeriod_eq_minimalRealPeriod,
    minimalRealPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod]

end WeierstrassCurve
