/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Module.BigOperators

/-!
# Summation by parts along a permutation

Let `τ` be a permutation of a finite type `ι` and `c : ι → ℤ`. Pairing the differences
`A q - A (τ q)` of a function `A : ι → G` with `c` gives the negative of the pairing of `A` with
the differences `c (τ⁻¹ q) - c q`. When these differences are the coefficients of a sum
`∑ k, ([y k] - [x k])` of differences of indicator functions, the pairing is therefore
`∑ k, (A (x k) - A (y k))` (`Equiv.Perm.sum_zsmul_sub_comp_eq_sum_sub`).

For a chain on the edges `q → τ q` of the cycles of `τ`, with coefficient `c q` on the edge leaving
`q`, the differences `c (τ⁻¹ q) - c q` form its boundary. Integrating the differences of a potential
`A` along the chain thus only depends on this boundary.
-/

public section

namespace Equiv.Perm

/-- **Summation by parts along a permutation.** If the differences `c (τ⁻¹ q) - c q` are the
coefficients of `∑ k, ([y k] - [x k])`, then
`∑ q, c q • (A q - A (τ q)) = ∑ k, (A (x k) - A (y k))`. -/
theorem sum_zsmul_sub_comp_eq_sum_sub {ι κ G : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [AddCommGroup G] (A : ι → G) (τ : Equiv.Perm ι) {c : ι → ℤ} {x y : κ → ι}
    (h : ∀ q, c (τ.symm q) - c q =
      ∑ k, ((Pi.single (y k) 1 : ι → ℤ) q - (Pi.single (x k) 1 : ι → ℤ) q)) :
    ∑ q, c q • (A q - A (τ q)) = ∑ k, (A (x k) - A (y k)) := by
  have hτ : ∑ q, c q • A (τ q) = ∑ q, c (τ.symm q) • A q :=
    τ.sum_comp' Finset.univ (fun i j ↦ c j • A i) (by simp)
  have key : ∑ q, (c (τ.symm q) - c q) • A q = ∑ k, (A (y k) - A (x k)) := by
    simp only [h, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [sub_smul, Finset.sum_sub_distrib, Fintype.sum_single_smul, one_zsmul]
  simp only [sub_smul, smul_sub, Finset.sum_sub_distrib] at key ⊢
  rw [hτ, ← neg_sub, key, neg_sub]

end Equiv.Perm
