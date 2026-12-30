/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Reindexing a double product over natural intervals by the total

A product of `G k m` over `1 ≤ k ≤ N` and `m ≤ N`, whose factors with `k + m > N` are trivial, is
the product over the totals `1 ≤ n ≤ N` of the products of `G k (n - k)` over `1 ≤ k ≤ n`
(`Finset.prod_Icc_prod_range_eq_prod_Icc_prod_Icc`, and its additive form
`Finset.sum_Icc_sum_range_eq_sum_Icc_sum_Icc`).
-/

public section

namespace Finset

/-- Reindexing a double product over `1 ≤ k ≤ N` and `m ≤ N` by the total `n = k + m`, when the
factors with `k + m > N` are trivial. -/
@[to_additive /-- Reindexing a double sum over `1 ≤ k ≤ N` and `m ≤ N` by the total `n = k + m`,
when the terms with `k + m > N` vanish. -/]
theorem prod_Icc_prod_range_eq_prod_Icc_prod_Icc {M : Type*} [CommMonoid M] {N : ℕ}
    (G : ℕ → ℕ → M) (hG : ∀ k m, N < k + m → G k m = 1) :
    ∏ k ∈ Icc 1 N, ∏ m ∈ range (N + 1), G k m = ∏ n ∈ Icc 1 N, ∏ k ∈ Icc 1 n, G k (n - k) := by
  rw [prod_sigma', prod_sigma']
  symm
  refine prod_of_injOn (fun x ↦ ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨n, k⟩ h ⟨n', k'⟩ h' heq
    simp only [coe_sigma, Set.mem_sigma_iff, coe_Icc, Set.mem_Icc] at h h'
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq ⊢
    omega
  · rintro ⟨n, k⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_Icc, Set.mem_Icc, coe_range, Set.mem_Iio] at h ⊢
    omega
  · rintro ⟨k, m⟩ h h'
    simp only [mem_sigma, mem_Icc, mem_range] at h
    refine hG k m (not_le.1 fun hkm ↦ h' ⟨⟨k + m, k⟩, ?_, by simp⟩)
    simp only [coe_sigma, Set.mem_sigma_iff, coe_Icc, Set.mem_Icc]
    omega

end Finset
