/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Regrouping a double sum by the values of a binary map

A double sum `∑ m ∈ s, ∑ n ∈ t, c (f m n) • w m n`, whose scalar depends on `(m, n)` only
through `f m n`, can be regrouped by the values of `f`: for any finset `u` containing them, it is
the sum over `k ∈ u` of `c k` times the sum of the `w m n` with `f m n = k`
(`TauCeti.sum_sum_smul_eq_sum_smul_sum_sum_ite`). For `f m n = m + n` this groups the product of
two trigonometric polynomials by frequency.
-/

public section

namespace TauCeti

open Finset

/-- **Regrouping a double sum by the values of a binary map.** If `f` maps `s × t` into `u`, then
`∑ m ∈ s, ∑ n ∈ t, c (f m n) • w m n` is the sum over `k ∈ u` of `c k` times the sum of the
`w m n` with `f m n = k`. -/
theorem sum_sum_smul_eq_sum_smul_sum_sum_ite {α β γ R M : Type*} [DecidableEq γ]
    [AddCommMonoid M] [DistribSMul R M] {s : Finset α} {t : Finset β} {u : Finset γ}
    {f : α → β → γ} (h : ∀ m ∈ s, ∀ n ∈ t, f m n ∈ u) (c : γ → R) (w : α → β → M) :
    ∑ m ∈ s, ∑ n ∈ t, c (f m n) • w m n =
      ∑ k ∈ u, c k • ∑ m ∈ s, ∑ n ∈ t, if f m n = k then w m n else 0 := by
  rw [← sum_product', ← sum_fiberwise_of_maps_to (g := fun p ↦ f p.1 p.2)
    fun p hp ↦ h _ (mem_product.1 hp).1 _ (mem_product.1 hp).2]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_product' (f := fun m n ↦ if f m n = k then w m n else 0), ← sum_filter, smul_sum]
  exact sum_congr rfl fun p hp ↦ by rw [(mem_filter.1 hp).2]

end TauCeti
