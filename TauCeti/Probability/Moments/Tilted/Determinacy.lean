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

For a probability law on the line with exponential moments only on one side of zero,
the moment-generating function still determines the law on any open interval of finite
moments. Tilting at an interior point translates the interval to a neighbourhood of zero,
where `TauCeti.Measure.ext_of_mgf` applies. This covers fully skewed stable laws.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti

/-- Two probability laws agree if their moment-generating functions agree near an interior
point of the exponential-integrability domain of the first law. The point can be nonzero. -/
theorem Measure.ext_of_mgf_eq_nhds {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t : ℝ} (ht : t ∈ interior (integrableExpSet id μ))
    (h : mgf id μ =ᶠ[𝓝 t] mgf id ν) : μ = ν := by
  have hμ := integrable_of_mem_integrableExpSet (interior_subset ht)
  have hν := mgf_pos_iff.mp (h.self_of_nhds ▸ mgf_pos hμ : 0 < mgf id ν t)
  have := isProbabilityMeasure_tilted hν
  have hs : Tendsto (t + ·) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using (continuous_const_add t).tendsto (0 : ℝ)
  have heq : μ.tilted (t * id ·) = ν.tilted (t * id ·) := by
    apply Measure.ext_of_mgf
    · rw [integrableExpSet_tilted_mul hμ, mem_interior_iff_mem_nhds]
      exact hs (mem_interior_iff_mem_nhds.mp ht)
    · filter_upwards [hs.eventually h] with s hs'
      rw [mgf_tilted_mul, mgf_tilted_mul, hs', h.self_of_nhds]
  rw [← tilted_neg_same hμ, heq, tilted_neg_same hν]

end TauCeti
