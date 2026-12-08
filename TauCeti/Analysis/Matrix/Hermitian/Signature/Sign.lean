/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Sylvester's law of inertia for diagonal sign matrices

For sign vectors `s : m → ℤˣ` and `t : n → ℤˣ` with `|m| = |n|` and a matrix `h` over `RCLike 𝕜`
with `hᴴ diag(s) h = diag(t)`, the two sign vectors agree up to a bijection of the index sets
(`Matrix.exists_equiv_of_conjTranspose_mul_diagonal_mul_eq`): the number of signs `+1` (and of
signs `-1`) is an invariant of the hermitian form.

## Attribution

Ported from `New.sylvester_law_of_inertia` in `src/Lib/General/LinearAlgebra/Eigenvalues.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descended from
https://github.com/lsernau/grh-lean), stated here for rectangular matrices with index sets of the
same size and over any `RCLike` field.
-/

public section

open Equiv Finset
open scoped ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- **Sylvester's law of inertia for sign matrices.** If `hᴴ diag(s) h = diag(t)` for sign
vectors `s` on `m` and `t` on `n`, with `|m| = |n|`, then some bijection `e : n ≃ m` has
`s (e j) = t j` for every `j`. -/
theorem exists_equiv_of_conjTranspose_mul_diagonal_mul_eq {s : m → ℤˣ} {t : n → ℤˣ}
    {h : Matrix m n 𝕜} (hcard : Fintype.card m = Fintype.card n)
    (hst : hᴴ * diagonal (fun i ↦ ((s i : ℤ) : 𝕜)) * h = diagonal (fun j ↦ ((t j : ℤ) : 𝕜))) :
    ∃ e : n ≃ m, ∀ j, s (e j) = t j := by
  let σ : n ≃ m := Fintype.equivOfCardEq hcard.symm
  let S : Matrix m m 𝕜 := diagonal fun i ↦ ((s i : ℤ) : 𝕜)
  let T : Matrix n n 𝕜 := diagonal fun j ↦ ((t j : ℤ) : 𝕜)
  -- Square up `h` along `σ`; a bijection `n ≃ n` matching the signs then gives `e`.
  let g : Matrix n n 𝕜 := h.submatrix σ id
  have hS : S.submatrix σ σ = diagonal fun j ↦ ((s (σ j) : ℤ) : 𝕜) := by
    simp [S, submatrix_diagonal_equiv, Function.comp_def]
  have hg : gᴴ * (diagonal fun j ↦ ((s (σ j) : ℤ) : 𝕜)) * g = T := by
    rw [← hS, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hst,
      submatrix_id_id]
  suffices ∃ τ : Perm n, ∀ j, s (σ (τ j)) = t j by
    obtain ⟨τ, hτ⟩ := this
    exact ⟨τ.trans σ, hτ⟩
  -- With `S' = diag(s ∘ σ)`, `gᴴ g + 1 = gᴴ (g + S' g T)` is positive definite. The entry `(i, j)`
  -- of `g + S' g T` vanishes when `s (σ i) ≠ t j`, so without such a `τ` every term of its
  -- determinant is zero.
  by_contra! hnone
  set S' : Matrix n n 𝕜 := diagonal fun j ↦ ((s (σ j) : ℤ) : 𝕜)
  have hsq (u : ℤˣ) : ((u : ℤ) : 𝕜) * ((u : ℤ) : 𝕜) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hTT : T * T = 1 := by simp [T, diagonal_mul_diagonal, hsq]
  have hfactor : gᴴ * g + 1 = gᴴ * (g + S' * g * T) := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, hTT]
  have hentry {i j : n} (hij : s (σ i) ≠ t j) : (g + S' * g * T : Matrix n n 𝕜) i j = 0 := by
    have hneg : t j = -s (σ i) := (Int.units_ne_iff_eq_neg.1 hij.symm)
    simp only [S', T, Matrix.add_apply, mul_diagonal, diagonal_mul, hneg, Units.val_neg,
      Int.cast_neg, mul_neg]
    rw [mul_right_comm, hsq, one_mul, add_neg_cancel]
  have hdet : (g + S' * g * T).det = 0 := by
    rw [det_apply']
    refine sum_eq_zero fun τ _ ↦ ?_
    obtain ⟨j, hj⟩ := hnone τ
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (hentry hj))
  apply (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self g)).det_pos.ne'
  rw [add_comm, hfactor, det_mul, hdet, mul_zero]

end Matrix
