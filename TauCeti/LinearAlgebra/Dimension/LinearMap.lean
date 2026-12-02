/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# The rank of a linear map conjugated by linear equivalences

Composing a linear map `f : M →ₗ[R] N` with linear equivalences on either side does not change its
rank: `LinearMap.rank_equiv_comp_comp` says that `e₂ ∘ₗ f ∘ₗ e₁` has the rank of `f`. Precomposing
with a surjection keeps the range, and postcomposing with an equivalence carries the range to an
isomorphic submodule. Mathlib has the inequalities `LinearMap.rank_comp_le_left` and
`LinearMap.rank_comp_le_right` for arbitrary composites; this is the equality for equivalences.
-/

public section

universe v

namespace LinearMap

variable {R M M' : Type*} {N N' : Type v} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N']
  [Module R N']

/-- Composing a linear map with linear equivalences on both sides does not change its rank. -/
theorem rank_equiv_comp_comp (e₁ : M' ≃ₗ[R] M) (e₂ : N ≃ₗ[R] N') (f : M →ₗ[R] N) :
    (e₂.toLinearMap ∘ₗ f ∘ₗ e₁.toLinearMap).rank = f.rank := by
  rw [rank, rank, range_comp, range_comp_of_range_eq_top _ e₁.range]
  exact e₂.rank_map_eq _

end LinearMap
