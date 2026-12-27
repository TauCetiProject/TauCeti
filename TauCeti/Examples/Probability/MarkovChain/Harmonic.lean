/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.Probability.RandomWalk.Group.Finite

/-!
# Harmonic functions of finite Markov chains: examples

For a random walk on a finite group whose steps generate the group, every vector fixed by the
transition matrix is constant and every shift-invariant event has probability `0` or `1`.

The Liouville property does not need irreducibility: a chain that jumps to a fixed state and stays
there has it, although it is not irreducible.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix

namespace TauCeti.Examples.MarkovChain

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {μ : Measure G} [IsProbabilityMeasure μ]

/-- A vector fixed by the transition matrix of a walk whose steps generate a finite group is
constant. -/
example [Fintype G] (hμ : Subgroup.closure {g | μ {g} ≠ 0} = ⊤) {u : G → ℝ}
    (hu : (Measure.multiplicativeWalk μ).transitionMatrix *ᵥ u = u) (x y : G) : u x = u y :=
  Kernel.hasLiouvilleProperty_iff.1
    ((Measure.hasLiouvilleProperty_multiplicativeWalk_iff_of_finite μ).2 hμ) u
    (measurable_of_finite u) ((Set.finite_range fun x => |u x|).bddAbove.imp fun _ hC x =>
      hC ⟨x, rfl⟩)
    (Kernel.isHarmonic_iff_transitionMatrix_mulVec_eq.2 hu) x y

/-- For a walk whose steps generate a finite group, the invariant σ-algebra is trivial from every
start. -/
example [Finite G] (hμ : Subgroup.closure {g | μ {g} ≠ 0} = ⊤) (x : G) {A : Set (ℕ → G)}
    (hA : MeasurableSet[MeasurableSpace.invariants (shift G)] A) :
    markovChainLaw (Measure.dirac x) (Measure.multiplicativeWalk μ) A = 0 ∨
      markovChainLaw (Measure.dirac x) (Measure.multiplicativeWalk μ) A = 1 :=
  Kernel.invariants_trivial_of_hasLiouvilleProperty
    ((Measure.hasLiouvilleProperty_multiplicativeWalk_iff_of_finite μ).2 hμ) _ hA

end Group

/-- The chain on two states that jumps to `true` and stays there has the Liouville property, but it
is not irreducible: it does not reach `false` from `true`. -/
example : (Kernel.const Bool (Measure.dirac true)).HasLiouvilleProperty ∧
    ¬ (Kernel.const Bool (Measure.dirac true)).IsIrreducible Measure.count := by
  have hconst : Kernel.const Bool (Measure.dirac true) =
      Kernel.deterministic (fun _ : Bool => true) measurable_const := by
    ext1 x
    rw [Kernel.const_apply, Kernel.deterministic_apply]
  rw [hconst, Kernel.hasLiouvilleProperty_iff_exists_forall_reaches,
    Kernel.isIrreducible_count_iff_forall_reaches]
  simp only [Kernel.reaches_deterministic]
  refine ⟨⟨true, fun _ => ⟨1, rfl⟩⟩, fun h => ?_⟩
  obtain ⟨n, hn⟩ := h true false
  rw [Function.iterate_fixed rfl] at hn
  exact Bool.noConfusion hn

end TauCeti.Examples.MarkovChain
