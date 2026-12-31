/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Countable dense subsets of half-planes

An open half-plane `{z | a < im z}` contains a countable set whose closure is the closed half-plane
`{z | a ≤ im z}` (`Complex.exists_countable_subset_closure_eq_setOfPred_le_im`). In this way a
property that holds almost surely at each point of the open half-plane holds almost surely at all
points of a set that accumulates at every point of the closed half-plane, boundary line included.
-/

public section

namespace Complex

/-- An open half-plane `{z | a < im z}` has a countable subset whose closure is the closed
half-plane `{z | a ≤ im z}`. -/
theorem exists_countable_subset_closure_eq_setOfPred_le_im (a : ℝ) :
    ∃ S ⊆ {z : ℂ | a < z.im}, S.Countable ∧ closure S = {z : ℂ | a ≤ z.im} := by
  obtain ⟨S, hS, hSc, hSd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {z : ℂ | a < z.im}).exists_countable_dense_subset
  refine ⟨S, hS, hSc, ?_⟩
  rw [← closure_setOfPred_lt_im]
  exact (closure_mono hS).antisymm (closure_minimal hSd isClosed_closure)

end Complex
