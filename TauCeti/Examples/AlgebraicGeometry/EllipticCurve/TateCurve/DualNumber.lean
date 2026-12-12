/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.DualNumber
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The Tate discriminant over the dual numbers

The discriminant of the Tate curve over `ℚ⟦q⟧` pulls back coefficientwise to the discriminant
over `ℚ[ε]⟦q⟧`. Multiplying the latter by `1 + ε` gives a series that no longer descends to `ℚ`,
although its reduction modulo `ε` agrees with the original series. Their difference over `ℚ[ε]`
squares to zero. The theorems `TauCeti.coeff_one_tateCurve_Δ` and `TauCeti.coeff_two_tateCurve_Δ`
give the coefficients in degrees one and two. The first coefficient of the deformed discriminant
is `1 + ε`, which witnesses the failure of descent.
-/

open scoped DualNumber
open PowerSeries WeierstrassCurve

namespace TauCeti.Examples

/-- The deformed discriminant has the same reduction as the pullback but does not descend. -/
example :
    let W := tateCurve.map (PowerSeries.map (Int.castRingHom ℚ))
    let j := PowerSeries.map (algebraMap ℚ ℚ[ε])
    let D := (W.map j).specialize Universal.curve.Δ
    let F := (1 + ε : ℚ[ε]) • D
    D = j (W.specialize Universal.curve.Δ) ∧ F ∉ Set.range j ∧
      PowerSeries.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom F = W.specialize Universal.curve.Δ ∧
      (F - D) ^ 2 = 0 ∧ coeff 1 F = 1 + ε ∧ coeff 2 F = -24 - 24 * ε := by
  dsimp only
  simp only [specialize_Δ, WeierstrassCurve.map_Δ]
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TrivSqZeroExt.algebraMap_eq_inlHom, PowerSeries.map,
      MvPowerSeries.smul_map_inlHom_mem_range_iff (σ := Unit)]
    intro h
    simpa [smul_eq_mul] using congrArg (coeff 1) h
  · have hproj : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp (algebraMap ℚ ℚ[ε]) =
        RingHom.id ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp_algebraMap
    rw [PowerSeries.map_smul_eq_smul_map, ← RingHom.comp_apply, ← PowerSeries.map_comp, hproj]
    simp
  · simp [add_smul, smul_pow]
  · simp [smul_eq_mul]
  · simp [smul_eq_mul, map_ofNat]
    ring

end TauCeti.Examples
