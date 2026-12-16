/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Summability
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Almost-sure homomorphism densities in binomial random graphs

For any sequence of random graphs with marginal laws `G(n, p)`, the homomorphism density of a
fixed finite pattern `F` converges almost surely to `p ^ e(F)`. No independence across sample
sizes is required. This supplies, in particular, simultaneous convergence of the edge and
4-cycle densities for proving almost-sure quasirandomness.

The summable deviation probabilities of graphon sampling
(`SimpleGraph.tsum_sampleGraph_homDensityFin_tail_ne_top`), specialized to a constant graphon,
transfer through the marginal laws. The first Borel--Cantelli convergence criterion
`TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top` then gives convergence.

## References

* L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012), §10.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits
open scoped Topology unitInterval

namespace SimpleGraph

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : I}

/-- For any coupling of binomial random graphs `G(n, p)`, the homomorphism density of a fixed
finite pattern `F` converges almost surely to `p ^ e(F)`. Independence across sizes is not
assumed. -/
theorem ae_tendsto_homDensityFin_of_hasLaw_binomialRandom
    {Gs : (n : ℕ) → Ω → SimpleGraph (Fin n)}
    (hGs : ∀ n, HasLaw (Gs n) (binomialRandom (Fin n) p) P)
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ homDensityFin F (Gs n ω)) atTop
      (𝓝 ((p : ℝ) ^ F.edgeFinset.card)) := by
  classical
  have hsum (ε : ℝ) (hε : 0 < ε) :
      (∑' n : ℕ, P {ω | ε ≤ dist (homDensityFin F (Gs (n + 1) ω))
        ((p : ℝ) ^ F.edgeFinset.card)}) ≠ ⊤ := by
    have hmeasure (n : ℕ) := (hGs (n + 1)).measure_eq
      (p := fun G ↦ ε ≤ dist (homDensityFin F G) ((p : ℝ) ^ F.edgeFinset.card))
      MeasurableSet.of_discrete
    simp_rw [hmeasure, Real.dist_eq]
    simpa only [sampleGraph_const, homDensity_const] using
      tsum_sampleGraph_homDensityFin_tail_ne_top F (Graphon.const (Measure.dirac ()) p) hε
  filter_upwards [TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top
    (fun ε hε ↦ hsum ε hε)] with ω hω
  exact (tendsto_add_atTop_iff_nat 1).1 hω

end SimpleGraph
