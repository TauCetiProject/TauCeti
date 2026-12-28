/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The change of variables `θ = π + 2 arctan x`

The Cayley angle `θ = π + 2 arctan x` (`TauCeti.cayleyAngle`), for which
`e^{iθ} = (x - i) / (x + i)` and `dθ = 2 dx / (1 + x ^ 2)`, is a measurable embedding
(`TauCeti.measurableEmbedding_cayleyAngle`) of the real line with range `(0, 2π)`. It pushes the
measure `2 dx / (1 + x ^ 2)` to Lebesgue measure on `(0, 2π)`
(`TauCeti.measurePreserving_cayleyAngle`). Applied to each coordinate, it pushes the measure
`∏ⱼ 2 / (1 + xⱼ ^ 2) dx` on a finite power of the line to Lebesgue measure on the same power of
`(0, 2π)` (`TauCeti.measurePreserving_pi_cayleyAngle`).
-/

public section

open MeasureTheory Set
open scoped Real

namespace TauCeti

/-- The Cayley angle is a measurable embedding of the line into itself. -/
theorem measurableEmbedding_cayleyAngle : MeasurableEmbedding cayleyAngle :=
  (continuous_iff_continuousAt.2 fun x ↦
    (hasDerivAt_cayleyAngle x).continuousAt).measurableEmbedding cayleyAngle_injective

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The Cayley angle, read modulo `2π`, is a measurable embedding of the line in the circle. -/
theorem measurableEmbedding_coe_cayleyAngle :
    MeasurableEmbedding fun x : ℝ ↦ (cayleyAngle x : AddCircle (2 * π)) := by
  have hcont : Continuous cayleyAngle :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_cayleyAngle x).continuousAt
  refine ((AddCircle.continuous_mk' _).comp hcont).measurableEmbedding fun x y h ↦ ?_
  have hmem (x : ℝ) : cayleyAngle x ∈ Ico 0 (0 + 2 * π) := by
    rw [zero_add]
    exact Ioo_subset_Ico_self (range_cayleyAngle ▸ mem_range_self x)
  exact cayleyAngle_injective (AddCircle.injOn_coe_Ico _ 0 (hmem x) (hmem y) h)

/-- **The Cayley angle pushes the density `2 / (1 + x ^ 2)` to Lebesgue measure**: the map
`x ↦ π + 2 arctan x` carries `2 dx / (1 + x ^ 2)` on the line to Lebesgue measure on
`(0, 2π)`. -/
theorem measurePreserving_cayleyAngle :
    MeasurePreserving cayleyAngle
      (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (2 * (1 + x ^ 2)⁻¹))
      (volume.restrict (Ioo 0 (2 * π))) := by
  refine ⟨measurableEmbedding_cayleyAngle.measurable, ?_⟩
  have h := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := 1) MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_cayleyAngle x).hasDerivWithinAt) cayleyAngle_injective.injOn
  have habs (x : ℝ) : |2 * (1 + x ^ 2)⁻¹| = 2 * (1 + x ^ 2)⁻¹ := abs_of_pos (by positivity)
  simpa only [habs, Pi.one_apply, mul_one, withDensity_one, image_univ, range_cayleyAngle,
    Measure.restrict_univ] using h

/-- **The Cayley angle change of variables in several variables**: applied to each coordinate, the
map `x ↦ π + 2 arctan x` carries Lebesgue measure on `ℝ^ι` with the density `∏ⱼ 2 / (1 + xⱼ ^ 2)`
to Lebesgue measure on `(0, 2π)^ι`. -/
theorem measurePreserving_pi_cayleyAngle (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun (x : ι → ℝ) i ↦ cayleyAngle (x i))
      (volume.withDensity fun x ↦ ENNReal.ofReal (∏ i, (2 * (1 + x i ^ 2)⁻¹)))
      (Measure.pi fun _ ↦ volume.restrict (Ioo 0 (2 * π))) := by
  have h := measurePreserving_pi (fun _ : ι ↦ _) (fun _ : ι ↦ _)
    fun _ ↦ measurePreserving_cayleyAngle
  rw [pi_withDensity _ fun _ ↦ by fun_prop, ← volume_pi] at h
  have hd (x : ι → ℝ) : ∏ i, ENNReal.ofReal (2 * (1 + x i ^ 2)⁻¹) =
      ENNReal.ofReal (∏ i, (2 * (1 + x i ^ 2)⁻¹)) :=
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity).symm
  simpa only [hd] using h

end TauCeti
