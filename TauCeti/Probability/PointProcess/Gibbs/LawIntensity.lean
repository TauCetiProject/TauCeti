/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.PointProcess
public import TauCeti.Probability.PointProcess.Stationary.Intensity
import TauCeti.Probability.PointProcess.Poisson.Intensity

/-!
# The intensity of a law of a point process on `ℝ^d`

For a measure `P` on the point measures on `ℝ^d`, the law of a point process, `lawIntensity P`
is the mean number `∫⁻ γ([0, 1)^d) dP` of points in the half-open unit cube. For a stationary law
it is the mean number of points per unit volume; for a non-stationary law it only counts the
points in `[0, 1)^d` (the law `δ_{δ_x}` of one point at `x` has intensity `1` for `x ∈ [0, 1)^d`
and `0` otherwise, by `TauCeti.lawIntensity_dirac`). No probability hypothesis is imposed on `P`.

## Main definitions

* `TauCeti.lawIntensity P`: the mean number of points of the law `P` in the unit cube `[0, 1)^d`.

## Main results

* `TauCeti.lawIntensity_eq_intensityDensity`: `lawIntensity P` is the intensity density on the
  unit cube of the identity process under `P`.
* `TauCeti.lawIntensity_dirac`: the law `δ_γ` concentrated at one point measure `γ` has intensity
  `γ([0, 1)^d)`; in particular the law `δ_0` of the empty configuration has intensity `0`.
* `TauCeti.lawIntensity_zero`: the zero measure has intensity `0`.
* `TauCeti.Probability.IsPoissonPointProcess.lawIntensity_map`: the law of a Poisson process with
  intensity measure `Λ` has intensity `Λ([0, 1)^d)`.
* `TauCeti.Probability.IsPoissonPointProcess.lawIntensity_map_smul_volume`: the law of the
  stationary Poisson process with intensity measure `c • volume`, for `c : ℝ≥0∞`, has
  intensity `c`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Proposition 8.2, p. 70 (the intensity of a stationary point process).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {d : ℕ}

/-- The **intensity of a law of a point process** on `ℝ^d`: the mean number
`∫⁻ γ([0, 1)^d) dP` of points in the half-open unit cube. -/
def lawIntensity (P : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ∫⁻ γ, (γ : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) ∂P

theorem lawIntensity_def (P : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))) :
    lawIntensity P = ∫⁻ γ, (γ : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) ∂P :=
  (rfl)

/-- The intensity of a law is the intensity density on the unit cube of the identity process
under the law. -/
theorem lawIntensity_eq_intensityDensity (P : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))) :
    lawIntensity P = Probability.intensityDensity P
      (fun γ ↦ (γ : LocallyFiniteMeasure (EuclideanSpace ℝ (Fin d)))) (unitCube d) := by
  rw [Probability.intensityDensity_toLocallyFinite,
    Measure.intensity_apply PointMeasure.measurable_toMeasure.aemeasurable
      (measurableSet_unitCube d), lawIntensity_def]

/-- The law concentrated at one point measure `γ` has intensity `γ([0, 1)^d)`. -/
@[simp]
theorem lawIntensity_dirac (γ : PointMeasure (EuclideanSpace ℝ (Fin d))) :
    lawIntensity (Measure.dirac γ) = (γ : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) := by
  rw [lawIntensity_def]
  exact lintegral_dirac' γ
    ((Measure.measurable_coe (measurableSet_unitCube d)).comp PointMeasure.measurable_toMeasure)

/-- The zero measure has intensity `0`. -/
@[simp]
theorem lawIntensity_zero :
    lawIntensity (0 : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))) = 0 := by
  rw [lawIntensity_def, lintegral_zero_measure]

end TauCeti

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {N : Ω → PointMeasure (EuclideanSpace ℝ (Fin d))} {Λ : Measure (EuclideanSpace ℝ (Fin d))}

/-- The law of a Poisson process with intensity measure `Λ` has intensity `Λ([0, 1)^d)`. -/
theorem IsPoissonPointProcess.lawIntensity_map (h : IsPoissonPointProcess P N Λ) :
    lawIntensity (P.map N) = Λ (unitCube d) := by
  rw [lawIntensity_def]
  exact (lintegral_map ((Measure.measurable_coe (measurableSet_unitCube d)).comp
    PointMeasure.measurable_toMeasure) h.measurable).trans
    (IsPoissonRandomMeasure.lintegral_apply h (measurableSet_unitCube d))

/-- The law of a stationary Poisson process with intensity measure `c • volume` on `ℝ^d` has
intensity `c`. -/
theorem IsPoissonPointProcess.lawIntensity_map_smul_volume {c : ℝ≥0∞}
    (h : IsPoissonPointProcess P N (c • volume)) : lawIntensity (P.map N) = c := by
  rw [h.lawIntensity_map, smul_apply, volume_unitCube, smul_eq_mul, mul_one]

end TauCeti.Probability
