/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Algebra.Squarefree

/-!
# Grouping products and sums by the largest square divisor

* `Finset.prod_Icc_eq_prod_squarefree` and `Finset.sum_Icc_eq_sum_squarefree` group
  positive integers by their square part.
* `Finset.prod_Icc_filter_odd_eq_prod_squarefree` and `Finset.sum_Icc_filter_odd_eq_sum_squarefree`
  restrict both factors to odd integers.
-/

public section

namespace Finset

/-- Group a product over positive integers up to `M` by their largest square divisor.
Its square root `r` and the squarefree quotient `k` need not be coprime. -/
@[to_additive /-- Group a sum over positive integers up to `M` by their largest square divisor.
Its square root `r` and the squarefree quotient `k` need not be coprime. -/]
theorem prod_Icc_eq_prod_squarefree {A : Type*} [CommMonoid A] (M : ℕ) (f : ℕ → A) :
    ∏ m ∈ Icc 1 M, f m =
      ∏ r ∈ Icc 1 M.sqrt,
        ∏ k ∈ Icc 1 (M / r ^ 2) with Squarefree k, f (r ^ 2 * k) := by
  rw [prod_sigma']
  symm
  refine prod_bij (fun p _ ↦ p.1 ^ 2 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨r, k⟩ h
    simp only [mem_sigma, mem_filter, mem_Icc] at h
    obtain ⟨⟨hr, -⟩, ⟨hk, hle⟩, -⟩ := h
    exact mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hr _) hk,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (pow_pos hr _)).mp hle⟩
  · rintro ⟨r, k⟩ h ⟨s, l⟩ h' (he : r ^ 2 * k = s ^ 2 * l)
    simp only [mem_sigma, mem_filter, mem_Icc] at h h'
    obtain ⟨hrs, hkl⟩ := h.2.2.associated_of_associated_sq_mul h'.2.2
      (Nat.ne_of_gt h.1.1) (Associated.of_eq he)
    obtain rfl := associated_iff_eq.mp hrs
    obtain rfl := associated_iff_eq.mp hkl
    rfl
  · intro m hm
    obtain ⟨hm, hM⟩ := mem_Icc.mp hm
    obtain ⟨k, r, hk, hr, rfl, hs⟩ := Nat.sq_mul_squarefree_of_pos hm
    refine ⟨⟨r, k⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_filter, mem_Icc]
    refine ⟨⟨hr, Nat.le_sqrt.mpr ?_⟩,
      ⟨hk, (Nat.le_div_iff_mul_le (pow_pos hr _)).mpr (by rwa [mul_comm])⟩, hs⟩
    rw [← sq]
    exact (Nat.le_mul_of_pos_right _ hk).trans hM

/-- Group a product over odd integers by their largest square divisor, keeping both the
square root and the squarefree quotient odd. -/
@[to_additive /-- Group a sum over odd integers by their largest square divisor, keeping both
the square root and the squarefree quotient odd. -/]
theorem prod_Icc_filter_odd_eq_prod_squarefree {A : Type*} [CommMonoid A] (M : ℕ)
    (f : ℕ → A) :
    ∏ m ∈ Icc 1 M with Odd m, f m =
      ∏ r ∈ Icc 1 M.sqrt with Odd r,
        ∏ k ∈ Icc 1 (M / r ^ 2) with Odd k ∧ Squarefree k, f (r ^ 2 * k) := by
  rw [prod_filter, prod_Icc_eq_prod_squarefree, prod_filter]
  refine prod_congr rfl fun r _ ↦ ?_
  by_cases hr : Odd r <;>
    simp [hr, Nat.odd_mul, Nat.odd_pow_iff, prod_filter, ← ite_and, and_comm]

end Finset
