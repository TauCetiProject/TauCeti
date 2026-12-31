/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Coordinates of products in a basis of an algebra

Let `b` be a basis of a possibly nonassociative algebra `A` over a semiring `R`, which need not be
commutative. The structure constants of `b` are the coordinates `b.repr (b i * b j) k` of the
products of its vectors. This file expresses the coordinates of any product in terms of them.

## Main results

* `Module.Basis.repr_mul`: the coordinates of a product in terms of the structure constants.
* `Module.Basis.exists_repr_ne_zero_of_repr_mul_ne_zero`: a basis vector occurring in `x * y`
  occurs in `b i * b j` for some `b i` occurring in `x` and some `b j` occurring in `y`.
* `Module.Basis.exists_repr_mul_repr_ne_zero`: if `x * y ≠ 0`, then some product of a coordinate of
  `x` and a coordinate of `y` is nonzero.
-/

public section

namespace Module.Basis

variable {R A ι : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] (b : Basis ι R A)

/-- The coordinates of a product in terms of the structure constants `b.repr (b i * b j) k` of the
multiplication. -/
theorem repr_mul (x y : A) (k : ι) :
    b.repr (x * y) k = (b.repr x).sum fun i r => (b.repr y).sum fun j s =>
      r * (s * b.repr (b i * b j) k) := by
  conv_lhs => rw [← b.linearCombination_repr x, ← b.linearCombination_repr y]
  -- Take the scalars of `x` out first, since `R` need not be commutative.
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, smul_mul_assoc]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]

/-- A basis vector occurring in `x * y` occurs in `b i * b j` for some `b i` occurring in `x` and
some `b j` occurring in `y`. -/
theorem exists_repr_ne_zero_of_repr_mul_ne_zero {x y : A} {k : ι} (h : b.repr (x * y) k ≠ 0) :
    ∃ i j, b.repr x i ≠ 0 ∧ b.repr y j ≠ 0 ∧ b.repr (b i * b j) k ≠ 0 := by
  rw [repr_mul] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact ⟨i, j, left_ne_zero_of_mul hj, left_ne_zero_of_mul (right_ne_zero_of_mul hj),
    right_ne_zero_of_mul (right_ne_zero_of_mul hj)⟩

/-- If `x * y` is nonzero, then some product of a coordinate of `x` and a coordinate of `y` is
nonzero. -/
theorem exists_repr_mul_repr_ne_zero {x y : A} (h : x * y ≠ 0) :
    ∃ i j, b.repr x i * b.repr y j ≠ 0 := by
  contrapose! h
  refine b.ext_elem fun k ↦ ?_
  rw [repr_mul]
  simp [Finsupp.sum, ← mul_assoc, h]

end Module.Basis
