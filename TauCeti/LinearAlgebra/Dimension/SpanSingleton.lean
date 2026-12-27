/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic

import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# The dimension of a subspace with one vector added

Adding a vector `u ∉ U` to a subspace `U` over a division ring raises its dimension, as a cardinal,
by exactly one (`TauCeti.rank_sup_span_singleton_eq_add_one`). Neither `U` nor the ambient space
need be finite-dimensional. For finite-dimensional `U` this is
`TauCeti.finrank_sup_span_singleton_eq_add_one`, from which it is derived; for
infinite-dimensional `U` both sides are the dimension of `U`.
-/

public section

namespace TauCeti

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/-- Adding a vector `u ∉ U` to a subspace `U` raises its dimension, as a cardinal, by one. -/
theorem rank_sup_span_singleton_eq_add_one {U : Submodule K E} {u : E} (hu : u ∉ U) :
    Module.rank K (U ⊔ K ∙ u : Submodule K E) = Module.rank K U + 1 := by
  by_cases hU : FiniteDimensional K U
  · rw [← Module.finrank_eq_rank, finrank_sup_span_singleton_eq_add_one hu, Nat.cast_add_one,
      Module.finrank_eq_rank]
  · have hU' : Cardinal.aleph0 ≤ Module.rank K U := by
      rwa [← not_lt, Module.rank_lt_aleph0_iff]
    refine le_antisymm ((Submodule.rank_add_le_rank_add_rank U (K ∙ u)).trans ?_) ?_
    · gcongr
      exact (rank_span_le _).trans (Cardinal.mk_singleton u).le
    · rw [Cardinal.add_one_eq hU']
      exact Submodule.rank_mono le_sup_left

end TauCeti
