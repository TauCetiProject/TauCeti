/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Decomposition.Basic

/-!
# Uniqueness of the extremal mixing law

A measure on the extreme Gibbs probability measures is determined by its barycentre. Here a
mixing law is a measure `ξ : Measure (Measure X)` almost surely carried by the extreme Gibbs
probability measures, and its barycentre is `ξ.join`: on each measurable event `B`, this is
`∫⁻ ν, ν B ∂ξ`.

The universal tail kernel of `TauCeti.Specification.exists_extremalDecomposition` recovers the
mixing law from its barycentre. Indeed, under any extreme Gibbs measure `ν` the kernel equals
`ν` almost surely, so pushing `ν` forward gives `dirac ν`. Integrating this identity against the
mixing law proves that pushing its barycentre forward recovers the original law. Consequently
two extremal decompositions of the same Gibbs measure have the same weights.

No probability or finiteness assumption on the mixing laws is required: normalization is needed
only for their component measures, which are extreme Gibbs probability measures.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 6.72, p. 318.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011), Theorem 7.26.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Specification

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S] [MeasurableSpace S]
  {X : Subshift Γ I S} {γ : Specification X}
  [Countable I] [Finite S] [DiscreteTopology S] [DiscreteMeasurableSpace S]

/-- **Uniqueness of the extremal mixing law.** Two measures almost surely carried by the extreme
Gibbs probability measures have the same barycentre if and only if they are equal. In particular,
the probability law of the extreme components in a Gibbs decomposition is unique. -/
theorem join_eq_join_iff_of_ae_mem_extremePoints {ξ η : Measure (Measure X)}
    (hξ : ∀ᵐ ν ∂ξ, ν ∈ extremePoints ℝ≥0∞ γ.gibbsMeasures)
    (hη : ∀ᵐ ν ∂η, ν ∈ extremePoints ℝ≥0∞ γ.gibbsMeasures) :
    ξ.join = η.join ↔ ξ = η := by
  obtain ⟨Q, -, hQ⟩ := exists_extremalDecomposition γ
  have hmQ : Measurable (fun ω => Q ω) := Q.measurable.mono X.iInf_exterior_le le_rfl
  -- The same kernel recovers every mixing law, regardless of its total mass.
  have recover (ρ : Measure (Measure X))
      (hρ : ∀ᵐ ν ∂ρ, ν ∈ extremePoints ℝ≥0∞ γ.gibbsMeasures) :
      ρ.join.map (fun ω => Q ω) = ρ := by
    rw [Measure.join_eq_bind, Measure.map_bind measurable_id.aemeasurable hmQ.aemeasurable]
    calc
      ρ.bind (fun ν => ν.map (fun ω => Q ω)) = ρ.bind Measure.dirac := by
        apply Measure.bind_congr_right
        filter_upwards [hρ] with ν hν
        have : IsProbabilityMeasure ν := (mem_gibbsMeasures_iff.1 hν.1).1
        simpa only [Measure.map_const, measure_univ, one_smul] using Measure.map_congr (hQ ν hν)
      _ = ρ := Measure.bind_dirac
  exact ⟨fun h => (recover ξ hξ).symm.trans
    ((congrArg (Measure.map (fun ω => Q ω)) h).trans (recover η hη)), fun h => h ▸ rfl⟩

end TauCeti.Specification
