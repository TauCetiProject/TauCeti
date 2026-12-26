/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrability from a centered first moment

If `f` is almost everywhere strongly measurable and `dist x c * ‖f x‖` is integrable, then `f` is
integrable away from the center `c`, as `dist x c` is bounded below there. So `f` is integrable as
soon as it is integrable near `c`.

## Main results

* `MeasureTheory.IntegrableAtFilter.integrable_of_integrable_dist_mul_norm`: this criterion, for any
  measure on a pseudometric space.
* `Continuous.integrable_of_integrable_sub_smul`: a continuous function on `ℝ` whose centered
  first moment `(x - c) • f x` is integrable against a locally finite measure is itself integrable.
-/

public section

open MeasureTheory
open scoped Topology

/-- If `f` is almost everywhere strongly measurable and integrable near `c`, and
`x ↦ dist x c * ‖f x‖` is integrable, then `f` is integrable. -/
theorem MeasureTheory.IntegrableAtFilter.integrable_of_integrable_dist_mul_norm {X E : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {c : X} (hc : IntegrableAtFilter f (𝓝 c) μ)
    (hf : AEStronglyMeasurable f μ) (h : Integrable (fun x ↦ dist x c * ‖f x‖) μ) :
    Integrable f μ := by
  obtain ⟨u, hu, hfu⟩ := hc
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  -- Off this set `‖f x‖ ≤ ε⁻¹ * (dist x c * ‖f x‖)`, and it is contained in `Metric.ball c ε`.
  set s := {x | dist x c * ‖f x‖ < ε * ‖f x‖}
  have hs : NullMeasurableSet s μ :=
    nullMeasurableSet_lt h.aemeasurable (hf.norm.aemeasurable.const_mul ε)
  have hsu : s ⊆ u := fun x hx ↦ hεu (lt_of_mul_lt_mul_right hx (norm_nonneg _))
  rw [← integrableOn_univ, ← Set.union_compl_self s]
  refine (hfu.mono_set hsu).union <| (h.const_mul ε⁻¹).integrableOn.mono' hf.restrict <|
    (ae_restrict_iff'₀ hs.compl).2 <| .of_forall fun x hx ↦ ?_
  rwa [← div_eq_inv_mul, le_div_iff₀' hε, ← not_lt]

namespace Continuous

/-- A continuous function `f : ℝ → E` whose centered first moment `(x - c) • f x` is integrable
against a locally finite measure `ρ` is itself integrable against `ρ`. -/
theorem integrable_of_integrable_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ] {c : ℝ} {f : ℝ → E}
    (hf : Continuous f) (hxf : Integrable (fun x => (x - c) • f x) ρ) : Integrable f ρ :=
  (hf.locallyIntegrable c).integrable_of_integrable_dist_mul_norm hf.aestronglyMeasurable
    (by simpa [norm_smul, Real.dist_eq] using hxf.norm)

end Continuous
