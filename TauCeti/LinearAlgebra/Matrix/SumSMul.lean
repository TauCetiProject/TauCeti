/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.BigOperators

/-!
# Linear combinations with the entries of a product of matrices

For matrices `X` and `Y` and vectors `v j` in a module, the double sum of
`(X k i * Y i j) • v j` is the linear combination of the `v j` with the entries of row `k` of
`X * Y`. If `X * Y = 1`, it is `v k`.
-/

public section

namespace Matrix

variable {R M κ ι κ' : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Fintype ι]

/-- The linear combination with the products of the entries of row `k` of `X` with the entries of
`Y` is the linear combination with row `k` of `X * Y`. -/
theorem sum_sum_mul_smul [Fintype κ'] (X : Matrix κ ι R) (Y : Matrix ι κ' R) (v : κ' → M)
    (k : κ) : ∑ i, ∑ j, (X k i * Y i j) • v j = ∑ j, (X * Y) k j • v j := by
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_smul]

/-- If `X * Y = 1`, then expanding with the entries of `X` and `Y` gives back the vector. -/
theorem sum_sum_mul_smul_of_mul_eq_one [Fintype κ] [DecidableEq κ] {X : Matrix κ ι R}
    {Y : Matrix ι κ R} (h : X * Y = 1) (v : κ → M) (k : κ) :
    ∑ i, ∑ j, (X k i * Y i j) • v j = v k := by
  simp [sum_sum_mul_smul, h, Matrix.one_apply]

end Matrix
