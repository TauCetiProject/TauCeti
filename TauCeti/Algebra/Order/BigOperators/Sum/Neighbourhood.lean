/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Finset.SumComm

/-!
# Sums over symmetric neighbourhoods of bounded size

Let `N : ι → Finset ι` be a symmetric family of neighbourhoods (`j ∈ N i ↔ i ∈ N j`) with at most
`D` elements each. Summing a nonnegative `a i + a j` over the pairs `(i, j)` with `j ∈ N i` counts
each `a i` at most `2 D` times: `Finset.sum_sum_add_le_of_symm`. This bounds, for instance, a sum
over the edges of a dependency graph of per-vertex quantities such as `E Xᵢ⁴ + E Xⱼ⁴` by `2 D`
times their total.
-/

public section

namespace Finset

/-- For symmetric neighbourhoods `N` with at most `D` elements and nonnegative `a`, summing
`a i + a j` over `i` and `j ∈ N i` gives at most `2 D ∑ i, a i`. -/
theorem sum_sum_add_le_of_symm {ι R : Type*} [Fintype ι] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {N : ι → Finset ι} (hN : ∀ i j, j ∈ N i ↔ i ∈ N j) {D : ℕ}
    (hD : ∀ i, (N i).card ≤ D) {a : ι → R} (ha : ∀ i, 0 ≤ a i) :
    ∑ i, ∑ j ∈ N i, (a i + a j) ≤ 2 * D * ∑ i, a i := by
  have hle : ∑ i, (N i).card • a i ≤ ∑ i, D • a i :=
    sum_le_sum fun i _ ↦ nsmul_le_nsmul_left (ha i) (hD i)
  rw [two_mul, add_mul, ← nsmul_eq_mul, ← sum_nsmul]
  simp only [sum_add_distrib, sum_const]
  rw [sum_sum_eq_sum_card_nsmul_of_symm hN]
  exact add_le_add hle hle

end Finset
