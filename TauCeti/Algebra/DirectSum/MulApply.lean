/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.Order.Antidiag.Prod

/-!
# The homogeneous parts of a product in a graded ring

In a graded ring `⨁ i, A i`, the part of degree `n` of a product `x y` is the sum of the products
`xᵢ yⱼ` of the homogeneous parts of the factors with `i + j = n`
(`DirectSum.mul_apply_eq_sum_antidiagonal`). This is the external counterpart of Mathlib's
`DirectSum.coe_mul_apply_eq_sum_antidiagonal`, which is for gradings by subobjects of a ring. For
example, the degree two part of the Whitney product formula for total Stiefel–Whitney classes is
`w₂(E) = w₂(E') + w₁(E') w₁(E'') + w₂(E'')`.
-/

public section

open Finset

namespace DirectSum

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]

/-- The part of degree `n` of a product `x y` in a graded ring is the sum of the products `xᵢ yⱼ` of
homogeneous parts with `i + j = n`. -/
theorem mul_apply_eq_sum_antidiagonal [AddMonoid ι] [HasAntidiagonal ι]
    [GNonUnitalNonAssocSemiring A] (x y : ⨁ i, A i) (n : ι) :
    (x * y) n = ∑ ij ∈ antidiagonal n, (of A ij.1 (x ij.1) * of A ij.2 (y ij.2)) n := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x z hx hz => simp only [add_mul, add_apply, hx, hz, map_add, sum_add_distrib]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => simp only [mul_add, add_apply, hy, hz, map_add, sum_add_distrib]
    | of j b =>
      -- Only the pair `(i, j)` contributes, and it is in the antidiagonal exactly when `i + j = n`.
      rw [sum_eq_single (i, j)]
      · simp
      · rintro ⟨k, l⟩ - hkl
        obtain hk | hl : k ≠ i ∨ l ≠ j := by simpa [Prod.ext_iff, imp_iff_not_or] using hkl
        · simp [of_eq_of_ne _ _ _ hk]
        · simp [of_eq_of_ne _ _ _ hl]
      · intro hij
        rw [of_eq_same, of_eq_same, of_mul_of]
        exact of_eq_of_ne _ _ _ fun h ↦ hij (mem_antidiagonal.2 h.symm)

end DirectSum
