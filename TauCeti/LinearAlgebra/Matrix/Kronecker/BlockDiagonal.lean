/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Kronecker products with block-diagonal matrices

Identities for matrices of the form `Matrix.blockDiagonal u ⊗ₖ A`, mapping vectors from
`(m' × o) × n'` to `(m × o) × n` by applying `u k` on the `m'`-factor at each block `k : o` and
`A` on the `n'`-factor.

## Main results

* `Matrix.blockDiagonal_kronecker_mulVec`: over any nonunital commutative semiring, the slice of
  `(blockDiagonal u ⊗ₖ A) *ᵥ ψ` at `x = (h', k)` is
  `A *ᵥ ∑ h, u k h' h • (fun l ↦ ψ ((h, k), l))`.
* `Matrix.blockDiagonal_kronecker_mul_blockDiagonal_kronecker_of_mul_eq_one`: when
  `∀ k, u k * u' k = 1`, `(blockDiagonal u ⊗ₖ A) * (blockDiagonal u' ⊗ₖ A')` cancels the
  block-diagonal factors and simplifies to `1 ⊗ₖ (A * A')`.
* `Matrix.mul_blockDiagonal_kronecker_mul_apply`: when `∀ k, u k * u' k = 1`, the `(i, j)` entry
  of `(P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S)` cancels `u` and `u'` and
  reduces to the blockwise pairing
  `∑ x : m × o, (fun l ↦ P i (x, l)) ⬝ᵥ ((A * A') *ᵥ fun l ↦ S (x, l) j)`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC),
`grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean` (`section Edgewise`:
`edgewise_mul`, `edgewise_mulVec`, `pairingMap_mul_nearInverse_apply`), generalized from
`CommRing` and `GL H O` to `[NonUnitalCommSemiring R]` / `[CommSemiring R]`, rectangular block
matrices, arbitrary one-sided inverse pairs `∀ k, u k * u' k = 1`, and distinct outer index types
`E`, `E'`.
-/

public section

open scoped Kronecker

namespace Matrix

section NonUnitalCommSemiring

variable {R o : Type*} [NonUnitalCommSemiring R] [DecidableEq o]

/-- The slice of `(blockDiagonal u ⊗ₖ A) *ᵥ ψ` at `x = (h', k)` is `A` applied to the linear
combination of the slices `ψ ((h, k), ·)` with coefficients `u k h' h`. -/
theorem blockDiagonal_kronecker_mulVec {m m' n n' : Type*} [Fintype m'] [Fintype o] [Fintype n']
    (u : o → Matrix m m' R) (A : Matrix n n' R) (ψ : (m' × o) × n' → R) (x : m × o) :
    (fun l : n ↦ ((blockDiagonal u ⊗ₖ A) *ᵥ ψ) (x, l)) =
      A *ᵥ ∑ h : m', u x.2 x.1 h • fun l : n' ↦ ψ ((h, x.2), l) := by
  ext l
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, Finset.mul_sum,
    Finset.sum_comm (γ := n'), mul_left_comm, mul_assoc]

end NonUnitalCommSemiring

section CommSemiring

variable {R o : Type*} [CommSemiring R] [DecidableEq o]

/-- When `u k * u' k = 1` for every block `k : o`, multiplying `blockDiagonal u ⊗ₖ A` by
`blockDiagonal u' ⊗ₖ A'` cancels the block-diagonal factors and leaves `1 ⊗ₖ (A * A')`. -/
theorem blockDiagonal_kronecker_mul_blockDiagonal_kronecker_of_mul_eq_one
    {m m' n n' n'' : Type*} [Fintype m'] [DecidableEq m] [Fintype o] [Fintype n']
    {u : o → Matrix m m' R} {u' : o → Matrix m' m R} (hu : ∀ k, u k * u' k = 1)
    (A : Matrix n n' R) (A' : Matrix n' n'' R) :
    (blockDiagonal u ⊗ₖ A) * (blockDiagonal u' ⊗ₖ A') =
      (1 : Matrix (m × o) (m × o) R) ⊗ₖ (A * A') := by
  rw [← mul_kronecker_mul, ← blockDiagonal_mul]
  simp only [hu, ← Pi.one_def, blockDiagonal_one]

/-- When `u k * u' k = 1` for every block `k : o`, the `(i, j)` entry of
`(P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S)` cancels the block-diagonal
factors and sums the `(A * A')`-pairings of the rows of `P` with the columns of `S` across all
`x : m × o`. -/
theorem mul_blockDiagonal_kronecker_mul_apply {m m' n n' n'' E E' : Type*} [Fintype m]
    [DecidableEq m] [Fintype m'] [Fintype o] [Fintype n] [Fintype n'] [Fintype n'']
    {u : o → Matrix m m' R} {u' : o → Matrix m' m R} (hu : ∀ k, u k * u' k = 1)
    (A : Matrix n n' R) (A' : Matrix n' n'' R) (P : Matrix E ((m × o) × n) R)
    (S : Matrix ((m × o) × n'') E' R) (i : E) (j : E') :
    ((P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S)) i j =
      ∑ x : m × o, (fun l : n ↦ P i (x, l)) ⬝ᵥ ((A * A') *ᵥ fun l : n'' ↦ S (x, l) j) := by
  have hprod : (P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S) =
      P * (((1 : Matrix (m × o) (m × o) R) ⊗ₖ (A * A')) * S) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockDiagonal u ⊗ₖ A),
      blockDiagonal_kronecker_mul_blockDiagonal_kronecker_of_mul_eq_one hu A A']
  rw [hprod, Matrix.mul_apply]
  simpa [Matrix.mul_apply, mulVec, dotProduct] using
    dotProduct_one_kronecker_mulVec (A * A') (fun y ↦ P i y) (fun y ↦ S y j)

end CommSemiring

end Matrix
