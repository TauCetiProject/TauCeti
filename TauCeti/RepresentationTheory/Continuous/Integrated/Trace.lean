/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Block

/-!
# Traces of integrated operators

Let `π` be a strongly continuous representation of a topological monoid `G` on a Hilbert space `H`,
and let `f` be a continuous function of compact support on `G` such that the integrated operator
`π(f) = ∫ g, f g • π g ∂μ` is trace class. If `H` is the Hilbert sum of closed invariant subspaces
`W i`, with subrepresentations `π_i`, then `Tr π(f) = ∑ i, Tr π_i(f)`, and the series converges
absolutely.

## Main results

* `ContRepresentation.hasSum_trace_integratedOperatorCc`: the trace of `π(f)` is the sum of the
  traces of the `π_i(f)`.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 3.
-/

public section

open MeasureTheory TauCeti
open scoped CompactlySupported

namespace ContRepresentation

variable {𝕜 G H ι : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H] {π : ContRepresentation 𝕜 G H}
  (hπ : ∀ v, Continuous fun g ↦ π g v) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- **The trace of an integrated operator along invariant subspaces.** If a Hilbert space is the
Hilbert sum of closed invariant subspaces `W i` of a strongly continuous representation `π` and
`π(f)` is trace class, the traces of `f` on the `W i` sum to the trace of `π(f)`. -/
theorem hasSum_trace_integratedOperatorCc {W : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (W i)]
    (hsum : IsHilbertSum 𝕜 (fun i ↦ W i) fun i ↦ (W i).subtypeₗᵢ)
    (hW : ∀ i g, ∀ v ∈ W i, π g v ∈ W i) {f : C_c(G, 𝕜)}
    (hf : integratedOperatorCc π hπ μ f ∈
      ((OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    HasSum (fun i ↦ (integratedOperatorCc (π.subrepresentation (W i) (hW i))
        (continuous_subrepresentation_apply hπ) μ f).trace)
      (integratedOperatorCc π hπ μ f).trace := by
  have h (i : ι) (w : W i) := coe_integratedOperatorCc_subrepresentation π hπ μ (hW i) f w
  convert hsum.hasSum_trace_restrict hf fun i w hw ↦ h i ⟨w, hw⟩ ▸ Subtype.property _ with i
  ext w
  exact h i w

end ContRepresentation
