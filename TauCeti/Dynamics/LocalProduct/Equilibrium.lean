/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Transitive
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Gibbs
public import TauCeti.Dynamics.LocalProduct
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.Ergodic
import TauCeti.Dynamics.LocalProduct.BowenProperty
import TauCeti.Dynamics.LocalProduct.Specification

/-!
# Unique equilibrium states for transitive hyperbolic homeomorphisms

Let `f` be a homeomorphism of a nonempty compact metric space with hyperbolic local product
structure (Bowen's axioms (A2) and (A3)) that is topologically transitive in forward time. Then
every Hölder potential `φ` has exactly one equilibrium state `μ_φ`. It is ergodic, it is a Gibbs
measure, at every sufficiently small scale, and it gives positive mass to every nonempty open set.
For `φ = 0` this is the unique measure of maximal entropy, Bowen's measure, and its entropy is
positive unless the space is finite.

The hyperbolic structure supplies the three hypotheses of Bowen's uniqueness theorem for
homeomorphisms with weak specification: `f` is expansive, it has weak specification because it is
transitive, and Hölder potentials have the Bowen property.

Transitivity cannot be dropped: the identity of a finite metric space with two points has
hyperbolic local product structure, and both point masses are measures of maximal entropy
(`TauCeti.Examples.LocalProductEquilibrium.not_existsUnique_isMeasureOfMaximalEntropy_refl`).

## Main results

* `Homeomorph.HasHyperbolicLocalProductStructure.exists_forall_isEquilibriumState_iff_eq`: a
  Hölder potential has an ergodic Gibbs equilibrium state of full support, and no other one.
* `Homeomorph.HasHyperbolicLocalProductStructure.existsUnique_isEquilibriumState`: uniqueness of
  the equilibrium state of a Hölder potential.
* `isEquilibriumState_iff_mem_invariantProbabilities_and_isGibbsMeasure`, in the same namespace:
  the equilibrium state of a Hölder potential is its only invariant Gibbs probability.
* `Homeomorph.HasHyperbolicLocalProductStructure.existsUnique_isMeasureOfMaximalEntropy`: there is
  a unique measure of maximal entropy.
* `Homeomorph.HasHyperbolicLocalProductStructure.measureEntropy_pos_of_isMeasureOfMaximalEntropy`:
  on an infinite space, the measure of maximal entropy has positive entropy.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397, Remark 4.4 and §8.
* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974), 193–202.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), 745–799, Theorem 5.5.
-/

public section

open Dynamics MeasureTheory Set TauCeti
open scoped NNReal

namespace Homeomorph.HasHyperbolicLocalProductStructure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {f : X ≃ₜ X}

/-- **Unique equilibrium states for transitive hyperbolic homeomorphisms.** Let `f` be a
topologically transitive homeomorphism of a nonempty compact metric space with hyperbolic local
product structure, and `φ` a Hölder potential with a positive exponent. There is an ergodic Gibbs
measure `μ` for `φ`, positive on nonempty open sets, and it is the only equilibrium state of `φ`. -/
theorem exists_forall_isEquilibriumState_iff_eq [Nonempty X]
    (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct f) X] (φ : C(X, ℝ)) {C θ : ℝ≥0}
    (hφ : HolderWith C θ φ) (hθ : 0 < θ) :
    ∃ μ : ProbabilityMeasure X, Ergodic f (μ : Measure X) ∧ IsGibbsMeasure f φ μ ∧
      (μ : Measure X).IsOpenPosMeasure ∧ ∀ ν, IsEquilibriumState f φ ν ↔ ν = μ := by
  obtain ⟨δ, hδ, hexp⟩ := hf.exists_isExpansive
  exact hexp.exists_forall_isEquilibriumState_iff_eq hδ f.continuous hf.hasWeakSpecification φ
    (hf.hasBowenProperty hφ hθ)

/-- **Uniqueness of the equilibrium state** of a Hölder potential, for a topologically transitive
homeomorphism of a nonempty compact metric space with hyperbolic local product structure. -/
theorem existsUnique_isEquilibriumState [Nonempty X] (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct f) X] (φ : C(X, ℝ)) {C θ : ℝ≥0}
    (hφ : HolderWith C θ φ) (hθ : 0 < θ) : ∃! μ, IsEquilibriumState f φ μ := by
  obtain ⟨μ, -, -, -, hμ⟩ := hf.exists_forall_isEquilibriumState_iff_eq φ hφ hθ
  exact ⟨μ, (hμ μ).2 rfl, fun ν ↦ (hμ ν).1⟩

/-- For a topologically transitive homeomorphism of a compact metric space with hyperbolic local
product structure and a Hölder potential, the equilibrium states are the invariant Gibbs
probabilities. -/
theorem isEquilibriumState_iff_mem_invariantProbabilities_and_isGibbsMeasure
    (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct f) X] (φ : C(X, ℝ)) {C θ : ℝ≥0}
    (hφ : HolderWith C θ φ) (hθ : 0 < θ) {μ : ProbabilityMeasure X} :
    IsEquilibriumState f φ μ ↔ μ ∈ invariantProbabilities f ∧ IsGibbsMeasure f φ μ := by
  have : Nonempty X := μ.nonempty
  obtain ⟨δ, hδ, hexp⟩ := hf.exists_isExpansive
  exact hexp.isEquilibriumState_iff_mem_invariantProbabilities_and_isGibbsMeasure hδ f.continuous
    hf.hasWeakSpecification φ (hf.hasBowenProperty hφ hθ)

/-- **Uniqueness of the measure of maximal entropy** (Bowen), for a topologically transitive
homeomorphism of a nonempty compact metric space with hyperbolic local product structure. -/
theorem existsUnique_isMeasureOfMaximalEntropy [Nonempty X]
    (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct f) X] :
    ∃! μ, IsMeasureOfMaximalEntropy f μ := by
  obtain ⟨δ, hδ, hexp⟩ := hf.exists_isExpansive
  exact hexp.existsUnique_isMeasureOfMaximalEntropy hδ f.continuous hf.hasWeakSpecification

omit [BorelSpace X] in
/-- For a topologically transitive homeomorphism of an infinite compact metric space with
hyperbolic local product structure, a measure of maximal entropy, which exists and is unique by
`Homeomorph.HasHyperbolicLocalProductStructure.existsUnique_isMeasureOfMaximalEntropy`, has
positive entropy. -/
theorem measureEntropy_pos_of_isMeasureOfMaximalEntropy [Infinite X]
    (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct f) X] {μ : ProbabilityMeasure X}
    (hμ : IsMeasureOfMaximalEntropy f μ) : 0 < measureEntropy (μ : Measure X) f :=
  EReal.coe_ennreal_pos.1 (hμ.measureEntropy_eq ▸ hf.coverEntropy_pos)

end Homeomorph.HasHyperbolicLocalProductStructure
