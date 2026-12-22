/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Summability
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Almost-sure density convergence from graphon sampling marginals

For any coupling of finite graphon samples, each fixed pattern's homomorphism density converges
almost surely to its graphon density. No independence or nesting across sample sizes is needed.
Specializing to a constant graphon supplies density convergence for binomial random graphs.

The summable tails in `SimpleGraph.tsum_sampleGraph_homDensityFin_tail_ne_top` transfer through
`ProbabilityTheory.HasLaw.measure_eq`; the Borel--Cantelli convergence criterion
`TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top` then gives the limit.

## References

* L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012), §10.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits
open scoped Topology

namespace SimpleGraph

/-- For any coupling of samples from a graphon `W`, the homomorphism density of a fixed finite
pattern `F` converges almost surely to its density in `W`. Independence across sizes is not
assumed. -/
theorem ae_tendsto_homDensityFin_of_hasLaw_sampleGraph
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (W : Graphon α μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Gs : (n : ℕ) → Ω → SimpleGraph (Fin n)}
    (hGs : ∀ n, HasLaw (Gs n) (sampleGraph W n) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ homDensityFin F (Gs n ω)) atTop (𝓝 (homDensity F W)) := by
  classical
  have hsum (ε : ℝ) (hε : 0 < ε) :
      (∑' n : ℕ, P {ω | ε ≤ dist (homDensityFin F (Gs (n + 1) ω))
        (homDensity F W)}) ≠ ⊤ := by
    have hmeasure (n : ℕ) := (hGs (n + 1)).measure_eq
      (p := fun G ↦ ε ≤ dist (homDensityFin F G) (homDensity F W))
      MeasurableSet.of_discrete
    simp_rw [hmeasure, Real.dist_eq]
    exact tsum_sampleGraph_homDensityFin_tail_ne_top F W hε
  filter_upwards [TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top
    (fun ε hε ↦ hsum ε hε)] with ω hω
  exact (tendsto_add_atTop_iff_nat 1).1 hω

end SimpleGraph
