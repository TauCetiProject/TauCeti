/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Closed
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Mixture
import TauCeti.Probability.Gibbs.Convergence
import TauCeti.Probability.Gibbs.Existence
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# Gibbs measures as the closed convex hull of finite-volume limits

Let `γ` be a specification on a subshift `X` over a countable index set and a countable discrete
alphabet, for instance a finite one. The finite-volume Gibbs measures `γ_{Λ_i} (· | ω)`, for
boundary conditions `ω ∈ X` and finite volumes `Λ_i` tending to `I`, determine the Gibbs measures
of `γ`: if `γ` is quasilocal, then the Gibbs probability measures are the weakly closed convex hull
of the weak limit points of the finite-volume Gibbs measures.

The convex hull is taken in the measures on `X`, with weights in `ℝ≥0∞`, as for the convexity of
the Gibbs measures in `TauCeti.Probability.Gibbs.Specification`; the closure is taken in the
probability measures.

## Main results

* `TauCeti.Specification.gibbsSet_eq_closure_convexHull`: for a quasilocal specification and finite
  volumes tending to `I`, the Gibbs set is the closed convex hull of the weak cluster points of the
  finite-volume Gibbs measures.

## Implementation notes

For a Gibbs measure `μ` and an increasing exhaustion, the finite-volume Gibbs measures converge
weakly, for `μ`-almost every boundary condition, to the conditional law of `μ` given the tail
σ-algebra. So `μ`, the mixture of its conditional laws, is a mixture of limits, and mixtures lie in
the closed convex hull (`MeasureTheory.ProbabilityMeasure.mem_closure_of_bind_eq`). The
decomposition into extreme Gibbs measures is not needed. The other inclusion is the fact that weak
limit points are Gibbs, with the convexity and closedness of the Gibbs set.

## References

* D. Ruelle, *Thermodynamic Formalism*, second edition, Cambridge University Press, 2004,
  Theorem 1.9(c), p. 18.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace TauCeti.Specification

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [Countable I] [TopologicalSpace S]
  [MeasurableSpace S] [Countable S] [DiscreteTopology S] [DiscreteMeasurableSpace S]
  {X : Subshift Γ I S} {γ : Specification X}

/-- **The Gibbs measures are the closed convex hull of the finite-volume limits** (Ruelle,
Theorem 1.9(c)). Let `γ` be a quasilocal specification and let `Λ n` be finite volumes tending
to `I`. The Gibbs probability measures form the weak closure of the set of the probability measures
that are convex combinations of weak cluster points of sequences `γ_{Λ n} (· | ω)`, `ω ∈ X`, of
finite-volume Gibbs measures. -/
theorem gibbsSet_eq_closure_convexHull (hγ : γ.IsQuasilocal) {Λ : ℕ → Finset I}
    (hΛ : Tendsto Λ atTop atTop) :
    γ.gibbsSet = closure {ρ : ProbabilityMeasure X | (ρ : Measure X) ∈ convexHull ℝ≥0∞
      ((↑) '' {ν : ProbabilityMeasure X | ∃ ω : X,
        MapClusterPt ν atTop fun n ↦ (γ.kernel (Λ n) ω).toProbabilityMeasure})} := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) (closure_minimal (fun ρ hρ ↦ ?_) ?_)
  · -- Pass to an increasing subsequence of the volumes.
    obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· ≤ ·) Λ
    have hg_atTop := g.strictMono.tendsto_atTop
    have hmono : Monotone (Λ ∘ g) := by
      refine monotone_nat_of_le_succ fun n ↦ hg.elim (fun h ↦ h n _ n.lt_succ_self) fun h ↦ ?_
      obtain ⟨m, hm, hnm⟩ :=
        (((hΛ.comp hg_atTop).eventually_ge_atTop (Λ (g 0))).and (eventually_gt_atTop 0)).exists
      exact absurd hm (h 0 m hnm)
    -- `μ` is the mixture of its conditional laws given the tail, which are limits.
    refine ProbabilityMeasure.mem_closure_of_bind_eq
      (by rw [ProbabilityMeasure.image_setOf_mem_convexHull]; exact convex_convexHull _ _)
      (Kernel.aemeasurable _) ?_ (TauCeti.Probability.comap_condExpKernel_comp X.iInf_exterior_le)
    filter_upwards [(mem_gibbsSet_iff.1 hμ).ae_tendsto_kernel_condExpKernel hmono
      (hΛ.comp hg_atTop)] with ω hω
    rw [ProbabilityMeasure.image_setOf_mem_convexHull, Kernel.comap_apply, id_eq]
    exact subset_convexHull _ _
      ⟨_, ⟨ω, .of_comp hg_atTop hω.mapClusterPt⟩, Measure.coe_toProbabilityMeasure _⟩
  · refine mem_gibbsSet_iff.2 (mem_gibbsMeasures_iff.1
      (convexHull_min ?_ γ.convex_gibbsMeasures hρ)).2
    rintro _ ⟨ν, ⟨ω, hω⟩, rfl⟩
    exact mem_gibbsMeasures_iff.2 ⟨inferInstance, isGibbs_of_mapClusterPt hγ hΛ ω hω⟩
  · simpa only [← mem_gibbsSet_iff, ofPred_mem_eq] using isClosed_setOf_isGibbs hγ

end TauCeti.Specification
