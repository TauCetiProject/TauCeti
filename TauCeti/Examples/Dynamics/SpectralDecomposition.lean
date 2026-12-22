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
    · change σ^[r * n] x = x
      rw [← Equiv.Perm.coe_pow, pow_mul]
      exact (IsFixedPt.perm_pow hx n).eq
    · obtain ⟨_, hy, rfl⟩ := hV
      exact hy

/-- **Check**: the swap of two points permutes its two pieces in a single cycle, so it is
topologically transitive. -/
theorem isTopologicallyTransitive_boolNot :
    IsTopologicallyTransitive (IterateMulAct ⇑Equiv.boolNot.toHomeomorphOfDiscrete) Bool := by
  refine (isSpectralDecomposition_singleton Equiv.boolNot).isTopologicallyTransitive_iff.2
    ⟨bijOn_univ.2 Equiv.boolNot.bijective, fun a _ b _ ↦ ?_⟩
  rcases Bool.eq_or_eq_not b a with rfl | rfl
  · exact .refl _ _
  · exact ⟨1, by simp⟩

/-- **Check**: the swap of two points has two pieces, so it is not topologically mixing. -/
theorem not_isTopologicallyMixing_boolNot :
    ¬ IsTopologicallyMixing Equiv.boolNot.toHomeomorphOfDiscrete := by
  rw [(isSpectralDecomposition_singleton Equiv.boolNot).isTopologicallyMixing_iff]
  exact not_subsingleton Bool

/-- **Check**: the identity of a finite discrete space with two points or more fixes every piece,
so it is not topologically transitive. -/
theorem not_isTopologicallyTransitive_refl {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [Finite X] [Nontrivial X] :
    ¬ IsTopologicallyTransitive
      (IterateMulAct ⇑(Equiv.refl X).toHomeomorphOfDiscrete) X := by
  rw [(isSpectralDecomposition_singleton (Equiv.refl X)).isTopologicallyTransitive_iff]
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨n, hn⟩ := h.2 (mem_univ x) (mem_univ y)
  exact hxy (by rwa [← Equiv.Perm.one_def, one_zpow, Equiv.Perm.one_apply] at hn)

end TauCeti.Examples
