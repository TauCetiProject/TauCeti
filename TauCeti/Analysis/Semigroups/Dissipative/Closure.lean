/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Dissipative.Relation
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

/-!
# Closures of dissipative operators

A densely defined dissipative partial linear map is closable and its closure remains
dissipative. If a positive scalar shift of the operator has dense range, its closure is
m-dissipative and generates a strongly continuous contraction semigroup. This form of the
generation criterion allows the range condition to be checked on an initial test domain.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
  Chapter 1, Lemma 2.11 and Theorem 2.12.
-/

public section

namespace TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X →ₗ.[ℝ] X}

/-- A densely defined dissipative operator is closable, even on an incomplete normed space. -/
theorem IsDissipative.isClosable (hA : IsDissipative A) (hdense : Dense (A.domain : Set X)) :
    A.IsClosable := by
  have hrel := (isDissipativeRel_graph_iff.mpr hA).topologicalClosure
  have hd : Dense (A.graph.topologicalClosure.map (LinearMap.fst ℝ X X) : Set X) := by
    apply hdense.mono
    rw [← A.graph_map_fst_eq_domain]
    exact Submodule.map_mono A.graph.le_topologicalClosure
  exact ⟨A.graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq _ fun _ hp hp0 =>
      hrel.snd_eq_zero_of_fst_eq_zero hd hp hp0).symm⟩

/-- The closure of a dissipative operator is dissipative. This also holds when the operator
is not closable, since Mathlib then defines its closure to be the original operator. -/
theorem IsDissipative.closure (hA : IsDissipative A) : IsDissipative A.closure := by
  by_cases hc : A.IsClosable
  · apply isDissipativeRel_graph_iff.mp
    rw [← hc.graph_closure_eq_closure_graph]
    exact (isDissipativeRel_graph_iff.mpr hA).topologicalClosure
  · rwa [LinearPMap.closure_def' hc]

variable [CompleteSpace X]

/-- A closable dissipative operator whose shift at one positive scalar has dense range
has m-dissipative closure. -/
theorem IsDissipative.isMDissipative_closure_of_denseRange (hA : IsDissipative A)
    (hc : A.IsClosable) {lambda : ℝ} (hlambda : 0 < lambda)
    (hrange : DenseRange fun x : A.domain => lambda • (x : X) - A x) :
    IsMDissipative A.closure := by
  have hclosed := LinearPMap.isClosed_range_smul_sub_of_norm_le
    hc.closure_isClosed hlambda (hA.closure lambda hlambda)
  have hrange' : DenseRange fun x : A.closure.domain => lambda • (x : X) - A.closure x := by
    apply hrange.mono
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hAy⟩ := LinearPMap.exists_of_le A.le_closure x
    exact ⟨y, by simp only [hy, hAy]⟩
  exact hA.closure.isMDissipative hlambda
    (Set.range_eq_univ.mp (hclosed.closure_eq ▸ hrange'.closure_range))

/-- **Generation from a dense resolvent range.** The closure of a densely defined dissipative
operator generates a contraction semigroup if a shift at one positive scalar has dense range. -/
theorem IsDissipative.exists_contractionSemigroup_generator_eq_closure_of_denseRange
    (hA : IsDissipative A) (hdense : Dense (A.domain : Set X))
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hrange : DenseRange fun x : A.domain => lambda • (x : X) - A x) :
    ∃ S : ContractionSemigroup X, S.toStronglyContinuousSemigroup.generator = A.closure :=
  IsMDissipative.exists_contractionSemigroup_generator_eq
    (hA.isMDissipative_closure_of_denseRange (hA.isClosable hdense) hlambda hrange)
    (hdense.mono A.le_closure.1)

end TauCeti.Semigroups
