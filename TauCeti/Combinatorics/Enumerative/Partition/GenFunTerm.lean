/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun

/-!
# The factors of partition generating functions

Mathlib's `Nat.Partition.hasProd_genFun` writes the generating function of partitions with
character `f` as the product of the factors `1 + genFunTerm f i`. When `f i 0 = 1`, the factor
for part `i` is the series `∑_j f(i, j) x^{ij}`, whose constant term `f(i, 0)` is the `1`
(`Nat.Partition.one_add_genFunTerm`). For instance, the weights `c multichoose j` give the
expansion of `(1 - xⁱ)^{-c}` and the weights `c choose j` that of `(1 + xⁱ)^c`.
-/

public section

open PowerSeries

namespace Nat.Partition

/-- If `f i 0 = 1`, the factor `1 + genFunTerm f i` for the part `i` is the series
`∑_j f(i, j) x^{ij}`, written by its coefficients. -/
theorem one_add_genFunTerm {R : Type*} [CommSemiring R] (f : ℕ → ℕ → R) {i : ℕ} (h : f i 0 = 1) :
    1 + genFunTerm f i = PowerSeries.mk fun m ↦ if i ∣ m then f i (m / i) else 0 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [genFunTerm, h]
  · simp [genFunTerm, coeff_one, hm]

end Nat.Partition
