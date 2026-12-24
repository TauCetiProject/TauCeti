/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.MeasureTheory.Measure.CayleyAngle

/-!
# The Cayley angle of a standard Cauchy variable is uniform

The Cayley angle `θ = π + 2 arctan x` (`TauCeti.cayleyAngle`), for which
`e^{iθ} = (x - i) / (x + i)`, maps the real line injectively into the circle of length `2π`, with
the single point `0` as complement of its range. Since `dθ = 2 dx / (1 + x ^ 2)`, it carries the
standard Cauchy distribution `dx / (π (1 + x ^ 2))` to the normalized Haar measure of the circle.

## Main results

* `TauCeti.measurableEmbedding_coe_cayleyAngle`: the Cayley angle, as a map from the line to the
  circle of length `2π`, is a measurable embedding.
* `TauCeti.measurePreserving_coe_cayleyAngle`: it carries `cauchyMeasure 0 1` to
  `AddCircle.haarAddCircle`.
-/

public section

open AddCircle MeasureTheory ProbabilityTheory Set
open scoped ENNReal Real

namespace TauCeti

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

/-- **The Cayley angle of a standard Cauchy variable is uniform on the circle.** The map
`x ↦ π + 2 arctan x` modulo `2π` carries the standard Cauchy distribution `dx / (π (1 + x ^ 2))`
to the Haar probability measure of the circle of length `2π`. -/
theorem measurePreserving_coe_cayleyAngle :
    MeasurePreserving (fun x : ℝ ↦ (cayleyAngle x : AddCircle (2 * π))) (cauchyMeasure 0 1)
      haarAddCircle := by
  have hmeas := measurableEmbedding_coe_cayleyAngle.measurable
  refine ⟨hmeas, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  have hT : ENNReal.ofReal (2 * π) ≠ 0 := by simp [Real.pi_pos]
  have hhaar : (haarAddCircle : Measure (AddCircle (2 * π))) =
      (ENNReal.ofReal (2 * π))⁻¹ • volume := by
    rw [volume_eq_smul_haarAddCircle, smul_smul, ENNReal.inv_mul_cancel hT ENNReal.ofReal_ne_top,
      one_smul]
  have hvol : ∫⁻ θ : AddCircle (2 * π), g θ =
      ∫⁻ x, ENNReal.ofReal (2 * (1 + x ^ 2)⁻¹) * g (cayleyAngle x) := by
    rw [← (AddCircle.measurePreserving_mk (2 * π) 0).lintegral_comp hg, zero_add,
      ← restrict_Ioo_eq_restrict_Ioc,
      ← measurePreserving_cayleyAngle.lintegral_comp (f := fun a : ℝ ↦ g a)
        (hg.comp (AddCircle.continuous_mk' _).measurable),
      lintegral_withDensity_eq_lintegral_mul (g := fun x ↦ g (cayleyAngle x)) _ (by fun_prop)
        (hg.comp hmeas)]
    simp only [Pi.mul_apply]
  rw [lintegral_map hg hmeas, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul (g := fun x ↦ g (cayleyAngle x)) _
      (measurable_cauchyPDF 0 1) (hg.comp hmeas), hhaar, lintegral_smul_measure, hvol, smul_eq_mul,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hT)]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (by positivity), cauchyPDF_def, cauchyPDFReal_def]
  congr 2
  rw [sub_zero, NNReal.coe_one]
  field_simp
  ring

end TauCeti
