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
# Unique equilibrium states for hyperbolic local product structure

Let `f` be a homeomorphism of a nonempty compact metric space with hyperbolic local product
structure (`Homeomorph.HasHyperbolicLocalProductStructure`). If `f` is topologically transitive in
forward time, then it is expansive, has weak specification, and every Hölder continuous potential
`φ` with a positive exponent has the Bowen property. Bowen's uniqueness theorem therefore yields a
unique equilibrium state for `φ`: it is ergodic, gives positive mass to every nonempty open set,
and is a Gibbs measure at all sufficiently small scales.

For the zero potential this gives a unique measure of maximal entropy, and the topological entropy
is positive unless the space is finite.

Forward transitivity cannot be weakened to transitivity of the `ℤ`-action: the shift on
nondecreasing two-sided binary sequences (`TauCeti.Examples.MonotoneShift.monotoneShift`) has
hyperbolic local product structure and a dense `ℤ`-orbit, yet has zero topological entropy and
infinitely many measures of maximal entropy.

## Main results

* `Homeomorph.HasHyperbolicLocalProductStructure.exists_forall_isEquilibriumState_iff_eq`:
  existence of an ergodic Gibbs equilibrium state of full support that is the unique equilibrium
  state of a Hölder potential.
* `Homeomorph.HasHyperbolicLocalProductStructure.existsUnique_isEquilibriumState`: uniqueness of
  the equilibrium state of a Hölder potential.
* `Homeomorph.HasHyperbolicLocalProductStructure.isEquilibriumState_iff_mem_invariantProbabilities_and_isGibbsMeasure`:
  the equilibrium states are precisely the invariant Gibbs probabilities.
* `Homeomorph.HasHyperbolicLocalProductStructure.ergodic_of_isEquilibriumState`: every equilibrium
  state of a Hölder potential is ergodic.
* `Homeomorph.HasHyperbolicLocalProductStructure.exists_forall_isMeasureOfMaximalEntropy_iff_eq`
  and `Homeomorph.HasHyperbolicLocalProductStructure.existsUnique_isMeasureOfMaximalEntropy`: the
  special case of zero potential.
* `Homeomorph.HasHyperbolicLocalProductStructure.finite_or_coverEntropy_pos`: the topological
  entropy is positive unless the space is finite.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397, Remark 4.4 and §8.1.
* R. Bowen, *Equilibrium states and the ergodic theory of Anosov diffeomorphisms*, Lecture Notes
  in Mathematics 470, Springer (1975).
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), Theorem 5.5.
-/

public section

open Dynamics MeasureTheory Set TauCeti
open scoped NNReal

namespace Homeomorph.HasHyperbolicLocalProductStructure

variable {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}

section Equilibrium

variable [Nonempty X] [MeasurableSpace X] [BorelSpace X]

/-- **Unique equilibrium states for transitive hyperbolic systems.** Let `f` be a homeomorphism of
a nonempty compact metric space with hyperbolic local product structure that is topologically
transitive in forward time, and let `φ` be Hölder continuous with positive exponent. Then there is
an ergodic Gibbs probability `μ` for `φ`, positive on every nonempty open set, such that the
equilibrium states of `φ` are exactly `μ`. -/
theorem exists_forall_isEquilibriumState_iff_eq (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct ⇑f) X] {φ : X → ℝ} {C θ : ℝ≥0}
    (hθ : 0 < θ) (hφ : HolderWith C θ φ) :
    ∃ μ : ProbabilityMeasure X, Ergodic f (μ : Measure X) ∧ IsGibbsMeasure f φ μ ∧
      (μ : Measure X).IsOpenPosMeasure ∧ ∀ ν, IsEquilibriumState f φ ν ↔ ν = μ := by
  obtain ⟨δ, hδ, hexp⟩ := hf.exists_isExpansive
  have h := hexp.exists_forall_isEquilibriumState_iff_eq hδ f.continuous hf.hasWeakSpecification
    ⟨φ, hφ.continuous hθ⟩ (hf.hasBowenProperty hφ hθ)
  simpa only [Homeomorph.coe_toEquiv, ContinuousMap.coe_mk] using h

/-- For a forward-transitive homeomorphism of a nonempty compact metric space with hyperbolic local
product structure, every Hölder potential with positive exponent has a unique equilibrium state. -/
theorem existsUnique_isEquilibriumState (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct ⇑f) X] {φ : X → ℝ} {C θ : ℝ≥0}
    (hθ : 0 < θ) (hφ : HolderWith C θ φ) : ∃! μ, IsEquilibriumState f φ μ := by
  obtain ⟨μ, -, -, -, hμ⟩ := hf.exists_forall_isEquilibriumState_iff_eq hθ hφ
  exact ⟨μ, (hμ μ).2 rfl, fun ν ↦ (hμ ν).1⟩

/-- For a forward-transitive homeomorphism of a nonempty compact metric space with hyperbolic local
product structure and a Hölder potential with positive exponent, the equilibrium states are
precisely the invariant Gibbs probabilities. -/
theorem isEquilibriumState_iff_mem_invariantProbabilities_and_isGibbsMeasure
    (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct ⇑f) X] {φ : X → ℝ} {C θ : ℝ≥0}
    (hθ : 0 < θ) (hφ : HolderWith C θ φ) {μ : ProbabilityMeasure X} :
    IsEquilibriumState f φ μ ↔ μ ∈ invariantProbabilities f ∧ IsGibbsMeasure f φ μ := by
  obtain ⟨δ, hδ, hexp⟩ := hf.exists_isExpansive
  have h := hexp.isEquilibriumState_iff_mem_invariantProbabilities_and_isGibbsMeasure hδ
    f.continuous hf.hasWeakSpecification ⟨φ, hφ.continuous hθ⟩ (hf.hasBowenProperty hφ hθ) (μ := μ)
  simpa only [Homeomorph.coe_toEquiv, ContinuousMap.coe_mk] using h

/-- For a forward-transitive homeomorphism of a nonempty compact metric space with hyperbolic local
product structure, every equilibrium state of a Hölder potential with positive exponent is
ergodic. -/
theorem ergodic_of_isEquilibriumState (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct ⇑f) X] {φ : X → ℝ} {C θ : ℝ≥0}
    (hθ : 0 < θ) (hφ : HolderWith C θ φ) {μ : ProbabilityMeasure X}
    (hμ : IsEquilibriumState f φ μ) : Ergodic f (μ : Measure X) := by
  obtain ⟨μ₀, herg, -, -, hμ₀⟩ := hf.exists_forall_isEquilibriumState_iff_eq hθ hφ
  exact (hμ₀ μ).1 hμ ▸ herg

/-- For a forward-transitive homeomorphism of a nonempty compact metric space with hyperbolic local
product structure, there is an ergodic Gibbs probability for `0`, positive on every nonempty open
set, which is the unique measure of maximal entropy. -/
theorem exists_forall_isMeasureOfMaximalEntropy_iff_eq
    (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct ⇑f) X] :
    ∃ μ : ProbabilityMeasure X, Ergodic f (μ : Measure X) ∧ IsGibbsMeasure f 0 μ ∧
      (μ : Measure X).IsOpenPosMeasure ∧ ∀ ν, IsMeasureOfMaximalEntropy f ν ↔ ν = μ := by
  simpa only [isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero, Pi.zero_def] using
    hf.exists_forall_isEquilibriumState_iff_eq (φ := (0 : X → ℝ)) (C := 0) (θ := 1)
      one_pos HolderWith.const

/-- For a forward-transitive homeomorphism of a nonempty compact metric space with hyperbolic local
product structure, there is a unique measure of maximal entropy. -/
theorem existsUnique_isMeasureOfMaximalEntropy (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct ⇑f) X] :
    ∃! μ, IsMeasureOfMaximalEntropy f μ := by
  obtain ⟨μ, -, -, -, hμ⟩ := hf.exists_forall_isMeasureOfMaximalEntropy_iff_eq
  exact ⟨μ, (hμ μ).2 rfl, fun ν ↦ (hμ ν).1⟩

end Equilibrium

/-- A forward-transitive homeomorphism of a compact metric space with hyperbolic local product
structure has positive topological entropy unless the space is finite. -/
theorem finite_or_coverEntropy_pos (hf : f.HasHyperbolicLocalProductStructure)
    [MulAction.IsTopologicallyTransitive (IterateMulAct ⇑f) X] :
    Finite X ∨ 0 < Dynamics.coverEntropy f univ :=
  (finite_or_infinite X).imp_right fun hinf ↦ by
    have : Infinite X := hinf
    exact hf.coverEntropy_pos

end Homeomorph.HasHyperbolicLocalProductStructure
