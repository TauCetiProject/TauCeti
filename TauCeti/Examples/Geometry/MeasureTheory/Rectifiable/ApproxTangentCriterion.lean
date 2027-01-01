/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.MeasureTheory.Rectifiable.CoordinateAxes
import TauCeti.Geometry.MeasureTheory.Rectifiable.ApproxTangentCriterion

/-!
# Checks for the rectifiability criterion

The criterion `MeasureTheory.Measure.eq_withDensity_of_ae_hasApproxTangentSpace` for measures on the
plane `ℝ² = EuclideanSpace ℝ (Fin 2)` and `k = 1`.

* *The coordinate axes.* `H¹⌞M`, for the union `M` of the coordinate axes, has an approximate
  tangent line at `H¹⌞M`-almost every point (`ae_exists_hasApproxTangentSpace_axes`), although it
  has none at the origin. The criterion recovers `H¹⌞M` from its density on the set where the
  tangent lines exist (`restrict_axes_eq_withDensity`).
* *Lebesgue measure and a point mass.* The hypothesis of the criterion fails for Lebesgue measure
  and for `δ₀` (`not_ae_exists_hasApproxTangentSpace_volume`,
  `not_ae_exists_hasApproxTangentSpace_dirac`). Neither is carried by a rectifiable set with a
  finite density.
-/

public section

open MeasureTheory Measure Set Module Filter
open scoped ENNReal NNReal

namespace TauCeti.Examples.ApproxTangentCriterion

open TauCeti.Examples.ApproxTangentSpace TauCeti.Examples.CoordinateAxes

/-- `H¹⌞M`, for the union `M` of the coordinate axes, has an approximate tangent line at almost
every point. -/
theorem ae_exists_hasApproxTangentSpace_axes :
    ∀ᵐ x ∂μHE[1].restrict axes, ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), finrank ℝ T = 1 ∧
      ∃ θ, (μHE[1].restrict axes).HasApproxTangentSpace x T θ := by
  have hm : MeasurableSet axes := by
    rw [axes_def]
    exact (xAxis.isClosed_of_finiteDimensional.union
      yAxis.isClosed_of_finiteDimensional).measurableSet
  have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2))
    (Nat.cast_pos.2 one_pos : (0 : ℝ) < (1 : ℕ))
  have h0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂μHE[1], x ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (euclideanHausdorffMeasure_eq_zero_iff.2
      (measure_singleton _))
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae h0] with x hx hx0
  rw [axes_def] at hx
  rcases hx with hx | hx
  · exact ⟨xAxis, finrank_xAxis, 1, hasApproxTangentSpace_axes_of_mem_xAxis hx hx0⟩
  · exact ⟨yAxis, finrank_yAxis, 1, hasApproxTangentSpace_axes_of_mem_yAxis hx hx0⟩

/-- The criterion recovers `H¹⌞M` from its density. -/
theorem restrict_axes_eq_withDensity :
    μHE[1].restrict axes = (μHE[1].restrict {x | ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      finrank ℝ T = 1 ∧ ∃ θ, (μHE[1].restrict axes).HasApproxTangentSpace x T θ}).withDensity
        ((μHE[1].restrict axes).upperDensity 1) :=
  eq_withDensity_of_ae_hasApproxTangentSpace ae_exists_hasApproxTangentSpace_axes

/-- The hypothesis of the criterion fails for Lebesgue measure on the plane and `k = 1`. -/
theorem not_ae_exists_hasApproxTangentSpace_volume :
    ¬ ∀ᵐ x : EuclideanSpace ℝ (Fin 2), ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      finrank ℝ T = 1 ∧ ∃ θ, volume.HasApproxTangentSpace x T θ := fun h ↦
  have ⟨x, _, hT, θ, hx⟩ := h.exists
  not_hasApproxTangentSpace_volume x hT θ hx

/-- The hypothesis of the criterion fails for the point mass `δ₀` and `k = 1`. -/
theorem not_ae_exists_hasApproxTangentSpace_dirac :
    ¬ ∀ᵐ x ∂Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)),
      ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), finrank ℝ T = 1 ∧
        ∃ θ, (Measure.dirac 0).HasApproxTangentSpace x T θ := by
  rw [ae_dirac_eq]
  exact fun ⟨_, hT, θ, h⟩ ↦ not_hasApproxTangentSpace_dirac hT θ h

end TauCeti.Examples.ApproxTangentCriterion
