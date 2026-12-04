/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.KakutaniTower.Induced

/-!
# The normalized Kakutani tower over an induced map

Let `T` preserve a finite measure `μ`, and let `A` be a measurable set whose forward saturation
has full measure. The tower projection `(y, k) ↦ T^[k] y` is a factor map from the Kakutani tower
over the induced map on `(X, μ.restrict A)`, with the return time as height, onto `(X, T, μ)`
(`TauCeti.isFactorMap_kakutaniTowerProjection`). So the tower has total mass `μ univ`
(`TauCeti.kakutaniTowerMeasure_univ_returnHeight`), and the projection is also a factor map
between the normalized probabilities: from the normalized tower measure
`TauCeti.kakutaniTowerNormalizedMeasure` to `μ[|univ] = (μ univ)⁻¹ • μ`
(`TauCeti.isFactorMap_kakutaniTowerProjection_normalized`). The normalized tower measure does not
change when the base measure is multiplied by a constant
(`TauCeti.kakutaniTowerNormalizedMeasure_smul`), so the base may equally carry the normalized
restriction `(μ A)⁻¹ • μ.restrict A`, which the induced map preserves.

## Main results

* `TauCeti.IsFactorMap.smul_measure`: factor maps between scaled measures.
* `TauCeti.kakutaniTowerNormalizedMeasure_smul`: the normalized tower measure is unchanged by
  scaling the base measure.
* `TauCeti.kakutaniTowerMeasure_univ_returnHeight`: the tower over the induced map has mass
  `μ univ`.
* `TauCeti.isFactorMap_kakutaniTowerProjection_normalized`,
  `TauCeti.isFactorMap_kakutaniTowerProjection_normalized_smul`: the normalized form of the factor
  map, with base measure `μ.restrict A` or `(μ A)⁻¹ • μ.restrict A`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Scaling both measures by the same constant preserves factor maps. -/
theorem IsFactorMap.smul_measure {π : X → Y} {T : X → X} {S : Y → Y} {μ : Measure X}
    {ν : Measure Y} (h : IsFactorMap π T S μ ν) (c : ℝ≥0∞) :
    IsFactorMap π T S (c • μ) (c • ν) :=
  ⟨h.measurePreserving.smul_measure c, Measure.smul_absolutelyContinuous.ae_le h.comp_ae_eq⟩

/-- The normalized tower measure does not change when the base measure is multiplied by a
constant `c ≠ 0, ∞`. -/
theorem kakutaniTowerNormalizedMeasure_smul (ν : Measure Y) (h : Y → ℕ+) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc : c ≠ ∞) :
    kakutaniTowerNormalizedMeasure (c • ν) h = kakutaniTowerNormalizedMeasure ν h := by
  rw [kakutaniTowerNormalizedMeasure_def, kakutaniTowerNormalizedMeasure_def,
    Measure.prod_smul_left]
  simp only [ProbabilityTheory.cond, smul_apply, Measure.restrict_smul, smul_smul,
    smul_eq_mul]
  rw [ENNReal.mul_inv (.inl hc₀) (.inl hc), mul_comm c⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hc₀ hc, mul_one]

variable {T : X → X} {A : Set X} {μ : Measure X}

/-- **Mass of the tower over the induced map.** For a measure-preserving `T` of a finite measure
space and a measurable `A` whose forward saturation has full measure, the tower over the induced
map, with base measure `μ.restrict A` and the return time as height, has total mass `μ univ`. -/
theorem kakutaniTowerMeasure_univ_returnHeight [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    kakutaniTowerMeasure (μ.restrict A) (returnHeight T A) univ = μ univ := by
  have h := measurePreserving_kakutaniTowerProjection hT hA hsat
  conv_rhs => rw [← h.map_eq]
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ]

/-- **The normalized tower over the induced map is an extension of the normalized system.** For
a measure-preserving `T` of a finite measure space and a measurable `A` whose forward saturation
has full measure, the projection `(y, k) ↦ T^[k] y` is a factor map from the normalized Kakutani
tower over the induced map on `(X, μ.restrict A)`, with the return time as height, onto
`(X, T, μ[|univ])`. -/
theorem isFactorMap_kakutaniTowerProjection_normalized [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    IsFactorMap (kakutaniTowerProjection T)
      (kakutaniTowerMap (inducedMap T A) (returnHeight T A)) T
      (kakutaniTowerNormalizedMeasure (μ.restrict A) (returnHeight T A)) μ[|univ] := by
  have h := (isFactorMap_kakutaniTowerProjection hT hA hsat).smul_measure (μ univ)⁻¹
  have hnorm : kakutaniTowerNormalizedMeasure (μ.restrict A) (returnHeight T A) =
      (μ univ)⁻¹ • kakutaniTowerMeasure (μ.restrict A) (returnHeight T A) := by
    rw [← kakutaniTowerMeasure_univ_returnHeight hT hA hsat, kakutaniTowerNormalizedMeasure_def,
      ProbabilityTheory.cond, kakutaniTowerMeasure_def, Measure.restrict_apply_univ]
  rw [hnorm, ProbabilityTheory.cond, Measure.restrict_univ]
  exact h

/-- The normalized form with the normalized restriction `(μ A)⁻¹ • μ.restrict A` as base measure,
which the induced map preserves (`TauCeti.measurePreserving_inducedMap_smul`). -/
theorem isFactorMap_kakutaniTowerProjection_normalized_smul [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    IsFactorMap (kakutaniTowerProjection T)
      (kakutaniTowerMap (inducedMap T A) (returnHeight T A)) T
      (kakutaniTowerNormalizedMeasure ((μ A)⁻¹ • μ.restrict A) (returnHeight T A)) μ[|univ] := by
  rcases eq_or_ne (μ A) 0 with hμA | hμA
  · rw [Measure.restrict_eq_zero.2 hμA, smul_zero, ← Measure.restrict_eq_zero.2 hμA]
    exact isFactorMap_kakutaniTowerProjection_normalized hT hA hsat
  rw [kakutaniTowerNormalizedMeasure_smul _ _ (ENNReal.inv_ne_zero.2 (measure_ne_top μ A))
    (ENNReal.inv_ne_top.2 hμA)]
  exact isFactorMap_kakutaniTowerProjection_normalized hT hA hsat

end TauCeti
