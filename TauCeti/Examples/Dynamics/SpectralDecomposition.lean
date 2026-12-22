/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Bool
public import TauCeti.Dynamics.SpectralDecomposition

/-!
# Spectral decompositions of finite systems

For a bijection of a finite discrete space, the points are the pieces of a spectral decomposition,
permuted by the bijection itself. The swap of two points permutes its two pieces in one cycle, so
it is topologically transitive, but it is not topologically mixing. The identity of a space with
two points or more fixes every piece, so it is not topologically transitive.
-/

public section

open Function MulAction Set

namespace TauCeti.Examples

/-- **Check**: a bijection `σ` of a finite discrete space has the spectral decomposition into
points, permuted by `σ`. -/
theorem isSpectralDecomposition_singleton {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [Finite X] (σ : Equiv.Perm X) :
    σ.toHomeomorphOfDiscrete.IsSpectralDecomposition (fun x : X ↦ {x}) σ where
  finite_index := inferInstance
  isClosed x := isClosed_discrete _
  nonempty x := singleton_nonempty x
  pairwise_disjoint _ _ h := disjoint_singleton.2 h
  iUnion_eq := iUnion_of_singleton X
  image_eq x := image_singleton
  eventually_nonempty x r _ hx U V _ hU _ hV := by
    refine .of_forall fun n ↦ ⟨x, ⟨x, ?_, ?_⟩, ?_⟩
    · obtain ⟨_, hy, rfl⟩ := hU
      exact ⟨hy, rfl⟩
    · rw [Equiv.toHomeomorphOfDiscrete, Equiv.coe_toHomeomorph, ← Equiv.Perm.coe_pow, pow_mul]
      exact (IsFixedPt.perm_pow hx n).eq
    · obtain ⟨_, hy, rfl⟩ := hV
      exact hy

/-- **Check**: the swap of two points is topologically transitive, so it permutes its two pieces in
a single cycle. -/
example : Equiv.boolNot.IsCycleOn univ :=
  (isSpectralDecomposition_singleton Equiv.boolNot).isTopologicallyTransitive_iff.1
    isTopologicallyTransitive_not

/-- **Check**: the swap of two points has more than one piece, so it is not topologically mixing. -/
example : ¬ IsTopologicallyMixing Equiv.boolNot.toHomeomorphOfDiscrete := by
  rw [(isSpectralDecomposition_singleton Equiv.boolNot).isTopologicallyMixing_iff]
  exact not_subsingleton Bool

/-- **Check**: the identity of a finite discrete space with two points or more is not topologically
transitive, so it does not permute its pieces in a single cycle. -/
example {X : Type*} [TopologicalSpace X] [DiscreteTopology X] [Finite X] [Nontrivial X] :
    ¬ (1 : Equiv.Perm X).IsCycleOn univ := fun h ↦
  not_isTopologicallyTransitive_id
    ((isSpectralDecomposition_singleton 1).isTopologicallyTransitive_iff.2 h)

end TauCeti.Examples
