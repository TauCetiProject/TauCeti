/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Extending isometric blocks to preserve a diagonal sign form

Extending a matrix `u` satisfying `uᴴ * u = 1` on a constant-sign coordinate block `σ(X)` by the
identity on the remaining coordinates gives a matrix `s` preserving the diagonal sign form
`J = Matrix.diagonal (fun i ↦ (ε i : R))`, i.e. `sᴴ * J * s = J`. The common sign `c` on `σ(X)`
may be either `1` or `-1`. When `R` is a commutative star ring (such as `ℂ`) or `u` is also
invertible, `s` lies in the indefinite unitary group of `J`. In the case `R = ℂ` with its usual
conjugation and topology, `u` is then unitary, so this modifies the `σ(X)` block of a `J`-unitary
matrix by a factor from the compact unitary group of `X` without leaving that group.

Concretely, for any injective coordinate map `σ : X → n`, any diagonal sign form
`J = Matrix.diagonal (fun i ↦ (ε i : R))` over a star ring `R` whose sign `ε (σ x) = c` is
constant along `σ(X)`, and any `u : Matrix X X R` with `uᴴ * u = 1`, the extension
`s = 1 + Q * (u - 1) * Qᴴ` (where `Q = (1 : Matrix n n R).submatrix id σ`) satisfies
`sᴴ * J * s = J`.

## Main results

* `TauCeti.conjTranspose_one_add_submatrix_one_mul_sub_one_mul_diagonal_mul`:
  `sᴴ * J * s = J` for `s = 1 + Q * (u - 1) * Qᴴ`.

## References

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.exists_unitary_sub_one_eq_inclMatrix`
  (`src/New/Appendix/DiscreteSeries/Localization.lean`), generalized from `USign ε`, `ℂ`,
  `e : X ⊕ Y ≃ n`, and `ε = +1` to any `[Ring R] [StarRing R]`, injective `σ : X → n`, and
  constant sign `c : ℤˣ` on `σ(X)`.
-/

public section

open Matrix
open scoped Matrix

namespace TauCeti

/-- Extending a matrix `u : Matrix X X R` with `uᴴ * u = 1` by the identity off an injective
coordinate subset `σ : X → n` of constant sign `ε (σ x) = c` yields a matrix
`s = 1 + Q * (u - 1) * Qᴴ` preserving `J = Matrix.diagonal (fun i ↦ (ε i : R))`. -/
theorem conjTranspose_one_add_submatrix_one_mul_sub_one_mul_diagonal_mul
    {n X R : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]
    [Ring R] [StarRing R] {σ : X → n} (hσ : Function.Injective σ)
    {ε : n → ℤˣ} {c : ℤˣ} (hε : ∀ x : X, ε (σ x) = c)
    {u : Matrix X X R} (hu : uᴴ * u = 1) :
    (1 + (1 : Matrix n n R).submatrix id σ * (u - 1) *
        ((1 : Matrix n n R).submatrix id σ)ᴴ)ᴴ *
      Matrix.diagonal (fun i ↦ (ε i : R)) *
      (1 + (1 : Matrix n n R).submatrix id σ * (u - 1) *
        ((1 : Matrix n n R).submatrix id σ)ᴴ) =
      Matrix.diagonal (fun i ↦ (ε i : R)) := by
  set J : Matrix n n R := Matrix.diagonal fun i ↦ (ε i : R)
  set Q : Matrix n X R := (1 : Matrix n n R).submatrix id σ
  have hQ_conj : Qᴴ = (1 : Matrix n n R).submatrix σ id := by
    simp only [Q, conjTranspose_submatrix, conjTranspose_one]
  have hQ_iso : Qᴴ * Q = 1 := by
    rw [hQ_conj]
    exact Matrix.submatrix_one_mul_submatrix_one ⟨σ, hσ⟩
  have hJ_Q : J * Q = (c : ℤ) • Q := by
    simpa [J, Q, Int.cast_smul_eq_zsmul] using
      Matrix.diagonal_mul_submatrix_one (α := R) (σ := σ)
        (d := fun i ↦ (ε i : R)) (c := ((c : ℤ) : R)) (fun x ↦ by simp [hε x])
  have hQ_J : Qᴴ * J = (c : ℤ) • Qᴴ := by
    simpa [J, hQ_conj, Int.cast_smul_eq_zsmul] using
      Matrix.submatrix_one_mul_diagonal (α := R) (σ := σ)
        (d := fun i ↦ (ε i : R)) (c := ((c : ℤ) : R)) (fun x ↦ by simp [hε x])
  have h_expand : (uᴴ - 1) + (u - 1) + (uᴴ - 1) * (u - 1) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hu]
    abel
  have h_conj : (1 + Q * (u - 1) * Qᴴ)ᴴ = 1 + Q * (uᴴ - 1) * Qᴴ := by
    simp only [conjTranspose_add, conjTranspose_one, conjTranspose_mul, conjTranspose_sub,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h_conj]
  calc (1 + Q * (uᴴ - 1) * Qᴴ) * J * (1 + Q * (u - 1) * Qᴴ)
      = J + Q * (uᴴ - 1) * (Qᴴ * J) + (J * Q) * (u - 1) * Qᴴ +
          Q * (uᴴ - 1) * ((Qᴴ * J) * Q) * (u - 1) * Qᴴ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc, add_assoc]
    _ = J + (c : ℤ) • (Q * ((uᴴ - 1) + (u - 1) + (uᴴ - 1) * (u - 1)) * Qᴴ) := by
        simp only [hJ_Q, hQ_J, Matrix.smul_mul, Matrix.mul_smul, hQ_iso, Matrix.mul_one,
          Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_assoc, add_assoc]
    _ = J := by rw [h_expand, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]

end TauCeti
