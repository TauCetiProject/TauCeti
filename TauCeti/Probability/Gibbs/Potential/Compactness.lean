/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Gibbs.Potential.APriori
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Probability.Gibbs.Potential.MarginalBounds
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Compactness

/-!
# Relative compactness of Gibbs measures

For a family of absolutely summable potentials with uniformly bounded seminorms at each site,
all Gibbs measures in the family have a common finite reference bound in each finite volume.
Consequently their union has compact closure in the topology of local convergence.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Theorem (4.23)(b), p. 72.

## Related formalization

M. Cipollina's [GibbsMeasure at 5700da9](https://github.com/or4nge19/GibbsMeasure/blob/5700da9/GibbsMeasure/Potential/Existence.lean)
gives the corresponding relative compactness result on the product space for an a priori
probability measure. It is a statement reference. Here the specification is on Tau Ceti's
full shift and the a priori measure may have any finite nonzero mass.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Potential

/-- The union of the Gibbs probability measures of a family of absolutely summable potentials
with uniformly bounded site seminorms has compact closure for local convergence. The bound
at each site may depend on the site. -/
public theorem isCompact_closure_iUnion_gibbsMeasures
    {Γ I E κ : Type*} [Group Γ] [MulAction Γ I] [Countable I] [DecidableEq I]
    [TopologicalSpace E] [MeasurableSpace E] [StandardBorelSpace E]
    (Φ : κ → Potential I E) (ρ : Measure E) [IsFiniteMeasure ρ] [NeZero ρ]
    (hm : ∀ k B, Measurable (Φ k B))
    (hb : ∀ k B, BddAbove (range fun x ↦ |Φ k B x|))
    (hs : ∀ k, (Φ k).IsAbsSummable)
    (hM : ∀ i : I, BddAbove (range fun k ↦ ∑' B : {B : Finset I | i ∈ B}, (Φ k).supNorm B)) :
    @IsCompact _ (localConvergence ((⊤ : Subshift Γ I E) : Set (I → E)))
      (@closure _ (localConvergence ((⊤ : Subshift Γ I E) : Set (I → E)))
        (⋃ k, ProbabilityMeasure.toMeasure ⁻¹'
          (gibbsSpecificationWith Γ
            ((hs k).isAdmissible (ρ := ρ) (hm k) (hb k))).gibbsMeasures)) := by
  let := localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))
  let _ : T2Space (ProbabilityMeasure (⊤ : Subshift Γ I E)) := t2Space_localConvergence
  choose M hM using hM
  let P (D : Finset I) := Measure.pi fun _ : D ↦ ρ
  let ν (D : Finset I) :=
    ENNReal.ofReal (Real.exp (2 * ∑ i ∈ D, M i)) • (((P D) univ)⁻¹ • P D)
  have (D : Finset I) : IsFiniteMeasure (ν D) := by
    constructor
    dsimp only [ν]
    rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hcompact (S : Set (I → E)) (hS : S = univ) :
      @IsCompact _ (localConvergence S) {μ : ProbabilityMeasure S |
        ∀ D : Finset I, μ.toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D} := by
    subst S
    exact isCompact_localConvergence_setOf_map_restrict_le ν
  apply (hcompact _ Subshift.coe_top).closure_of_subset
  intro μ hμ D
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hμ
  have hD (x : I → E) : |(Φ k).hamiltonian D x| ≤ ∑ i ∈ D, M i :=
    ((hs k).abs_hamiltonian_le (hb k) D x).trans
      (Finset.sum_le_sum fun i _ ↦ hM i (mem_range_self k))
  exact map_restrict_le_of_isGibbs_gibbsSpecificationWith _
    (Specification.mem_gibbsMeasures_iff.1 (mem_preimage.1 hk)).2 hD

end TauCeti.Potential
