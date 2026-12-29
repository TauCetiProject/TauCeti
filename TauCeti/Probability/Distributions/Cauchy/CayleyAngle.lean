/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.MeasureTheory.Measure.CayleyAngle
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The Cayley angle of a standard Cauchy variable is uniform

The Cayley angle `θ = π + 2 arctan x` (`TauCeti.cayleyAngle`), for which
`e^{iθ} = (x - i) / (x + i)`, maps the real line injectively into the circle of length `2π`, with
the single point `0` as complement of its range. Since `dθ = 2 dx / (1 + x ^ 2)`, it carries the
standard Cauchy distribution `dx / (π (1 + x ^ 2))` to the normalized Haar measure of the circle.
-/

public section

open AddCircle MeasureTheory ProbabilityTheory Set
open scoped ENNReal Real

namespace TauCeti

local instance cauchyCayleyAngleTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **The Cayley angle of a standard Cauchy variable is uniform on the circle.** The map
`x ↦ π + 2 arctan x` modulo `2π` carries the standard Cauchy distribution `dx / (π (1 + x ^ 2))`
to the Haar probability measure of the circle of length `2π`. -/
theorem measurePreserving_coe_cayleyAngle :
    MeasurePreserving (fun x : ℝ ↦ (cayleyAngle x : AddCircle (2 * π))) (cauchyMeasure 0 1)
      haarAddCircle := by
  have hm := AddCircle.measurePreserving_mk (2 * π) 0
  rw [zero_add, ← restrict_Ioo_eq_restrict_Ioc] at hm
  have h := (hm.comp measurePreserving_cayleyAngle).smul_measure (ENNReal.ofReal (2 * π))⁻¹
  rw [← haarAddCircle_eq_smul_volume, ← withDensity_smul _ (by fun_prop)] at h
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  suffices cauchyPDF 0 1 = (ENNReal.ofReal (2 * π))⁻¹ •
      (fun x : ℝ ↦ ENNReal.ofReal (2 * (1 + x ^ 2)⁻¹)) by
    rw [this]
    exact h
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (by positivity), cauchyPDF_def, cauchyPDFReal_def]
  congr 1
  rw [sub_zero, NNReal.coe_one]
  field_simp
  ring

end TauCeti
