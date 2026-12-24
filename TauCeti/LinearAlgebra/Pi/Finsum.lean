/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Tactic.Nontriviality

/-!
# Weighted sums of coordinate projections

`LinearMap.finsum_smul_proj_apply` evaluates a sum of projections using only the support
of the weights, even when some coordinates coincide.
-/

public section

namespace LinearMap

open scoped Classical in
/-- A weighted sum of projections evaluates to the corresponding sum of coordinates
for finitely supported weights, and to zero otherwise. -/
theorem finsum_smul_proj_apply {ι α R V : Type*} [CommSemiring R] [IsDomain R]
    [AddCommMonoid V] [Module R V] [Module.IsTorsionFree R V]
    (a : ι → R) (b : ι → α) (f : α → V) :
    (∑ᶠ k, a k • (proj (b k) : (α → V) →ₗ[R] V)) f =
      if h : (Function.support a).Finite then ∑ k ∈ h.toFinset, a k • f (b k) else 0 := by
  nontriviality V
  have hs : Function.support (fun k ↦ a k • (proj (b k) : (α → V) →ₗ[R] V)) =
      Function.support a := by
    refine (Function.support_smul a (fun k ↦ (proj (b k) : (α → V) →ₗ[R] V))).trans ?_
    rw [Function.support_eq_univ (f := fun k ↦ (proj (b k) : (α → V) →ₗ[R] V))
      (fun k ↦ ne_zero_of_surjective (proj_surjective (b k))), Set.inter_univ]
  split_ifs with h
  · rw [finsum_eq_sum_of_support_subset _ (s := h.toFinset), LinearMap.sum_apply]
    · simp
    rw [hs, Set.Finite.coe_toFinset]
  rw [finsum_of_infinite_support, LinearMap.zero_apply]
  rwa [hs]

end LinearMap
