/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.AlmostSure.Marginals

/-!
# Almost-sure homomorphism densities in binomial random graphs

For any sequence of random graphs with marginal laws `G(n, p)`, the homomorphism density of a
fixed finite pattern `F` converges almost surely to `p ^ e(F)`. No independence across sample
sizes is required. This supplies, in particular, simultaneous convergence of the edge and
4-cycle densities for proving almost-sure quasirandomness.

The general marginal-law convergence theorem
`SimpleGraph.ae_tendsto_homDensityFin_of_hasLaw_sampleGraph` specializes to a constant graphon
using `sampleGraph_const` and `homDensity_const`.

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
  simpa only [homDensity_const] using
    ae_tendsto_homDensityFin_of_hasLaw_sampleGraph F (Graphon.const (Measure.dirac ()) p)
      (fun n ↦ by simpa only [sampleGraph_const] using hGs n)

end SimpleGraph
