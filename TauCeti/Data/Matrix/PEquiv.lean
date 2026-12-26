/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.PEquiv

/-!
# Recognising the matrix of a bijection

Mathlib attaches to a bijection `e : m ≃ n` the matrix `e.toPEquiv.toMatrix`, whose entry at
`(i, j)` is `1` when `j = e i` and `0` otherwise. For `m = n` this is the permutation matrix
`Equiv.Perm.permMatrix`. This file characterises these matrices by their entries, for index types
that may be infinite: they are the matrices of zeros and ones with exactly one entry `1` in every
row and in every column (`Matrix.exists_eq_toMatrix_toPEquiv_iff`).
-/

public section

namespace Matrix

/-- **Matrices of bijections**: over coefficients with `1 ≠ 0`, a matrix is the matrix of a
bijection `m ≃ n` exactly when its entries are zeros and ones and every row and every column
contains exactly one entry `1`. -/
theorem exists_eq_toMatrix_toPEquiv_iff {m n α : Type*} [DecidableEq n] [Zero α] [One α]
    [NeZero (1 : α)] {A : Matrix m n α} :
    (∃ e : m ≃ n, A = e.toPEquiv.toMatrix) ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, ∃! j, A i j = 1) ∧ ∀ j, ∃! i, A i j = 1 := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ⟨e i, by simp, fun j ↦ ?_⟩,
      fun j ↦ ⟨e.symm j, by simp, fun i ↦ ?_⟩⟩
    · by_cases h : e i = j <;> simp [h]
    · by_cases h : e i = j <;> simp [h]
    · simp [Equiv.eq_symm_apply]
  · rintro ⟨h01, hrow, hcol⟩
    choose f hf hf' using hrow
    have hbij : f.Bijective := by
      refine ⟨fun i i' h ↦ (hcol (f i)).unique (hf i) (h ▸ hf i'), fun j ↦ ?_⟩
      obtain ⟨i, hi, -⟩ := hcol j
      exact ⟨i, (hf' i j hi).symm⟩
    obtain ⟨e, rfl⟩ : ∃ e : m ≃ n, ⇑e = f := ⟨.ofBijective f hbij, rfl⟩
    refine ⟨e, ?_⟩
    ext i j
    by_cases h : e i = j
    · simpa [← h] using hf i
    · simpa [h] using (h01 i j).resolve_right fun h1 ↦ h (hf' i j h1).symm

end Matrix
