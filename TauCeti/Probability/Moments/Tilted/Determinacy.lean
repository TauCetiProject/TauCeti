/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.Tilted.Basic

/-!
# Determinacy by exponential moments away from zero

For a nonzero measure on the line with exponential moments only on one side of zero,
the moment-generating function still determines the measure on any open interval of finite
moments. Tilting at an interior point translates the interval to a neighbourhood of zero,
where `TauCeti.Measure.ext_of_mgf` applies. This covers fully skewed stable laws.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti

/-- A nonzero measure is determined by its moment-generating function near any interior
point of its exponential-integrability domain. The point can be nonzero. -/
theorem Measure.ext_of_mgf_eq_nhds {μ ν : Measure ℝ} [NeZero μ] {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id μ))
    (h : mgf id μ =ᶠ[𝓝 t] mgf id ν) : μ = ν := by
  have hμ := integrable_of_mem_integrableExpSet (interior_subset ht)
  have hs : Tendsto (t + ·) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using (continuous_const_add t).tendsto (0 : ℝ)
  have heq : μ.tilted (t * id ·) = ν.tilted (t * id ·) := by
    apply Measure.ext_of_mgf
    · rw [integrableExpSet_tilted_mul hμ, mem_interior_iff_mem_nhds]
      exact hs (mem_interior_iff_mem_nhds.mp ht)
    · filter_upwards [hs.eventually h] with s hs'
      rw [mgf_tilted_mul, mgf_tilted_mul, hs', h.self_of_nhds]
  -- The common normalizing constant makes the two tilt densities identical.
  let D (x : ℝ) := ENNReal.ofReal (Real.exp (t * x) / mgf id μ t)
  have hD : Measurable D := by unfold D; fun_prop
  have hpos := mgf_pos_iff.mpr hμ
  have undo (ρ : Measure ℝ) : (ρ.withDensity D).withDensity (fun x ↦ (D x)⁻¹) = ρ :=
    withDensity_inv_same hD (ae_of_all _ fun x ↦ by unfold D; positivity)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have he : μ.withDensity D = ν.withDensity D := by
    have hnorm := h.self_of_nhds
    unfold mgf at hnorm
    unfold Measure.tilted at heq
    rw [← hnorm] at heq
    exact heq
  rw [← undo μ, he, undo ν]

end TauCeti
