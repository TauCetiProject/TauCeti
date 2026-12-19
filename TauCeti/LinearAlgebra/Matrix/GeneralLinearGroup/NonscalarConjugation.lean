/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.LinearCombination

/-!
# Conjugates of a nonscalar matrix with a changed diagonal entry

A matrix over a commutative ring that is not a scalar matrix has an invertible conjugate.
The diagonal entry of this conjugate at some index differs from the original entry.

## Main results

* `Matrix.exists_conj_diagonal_entry_ne`: a nonscalar matrix has a conjugate with a changed
  diagonal entry.

## References

* No external reference. The proof uses the elementary transvections of `Matrix.transvection`.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A matrix `A` over a commutative ring, with a finite index type with decidable equality,
that is not a scalar matrix has an invertible conjugate `V * A * W` with `V * W = 1` and
`W * V = 1`, whose diagonal entry at some index differs from the entry of `A`. -/
theorem exists_conj_diagonal_entry_ne (A : Matrix n n R) (hA : A ∉ Set.range (scalar n)) :
    ∃ i : n, ∃ V W : Matrix n n R, V * W = 1 ∧ W * V = 1 ∧ (V * A * W) i i ≠ A i i := by
  by_contra! h
  obtain ⟨k⟩ : Nonempty n := by
    by_contra hn; rw [not_nonempty_iff] at hn; exact hA ⟨0, Matrix.ext fun i _ => isEmptyElim i⟩
  have pair : ∀ a b : n, a ≠ b →
      (transvection a b (1 : R) * transvection a b (-1 : R) : Matrix n n R) = 1 ∧
      (transvection a b (-1 : R) * transvection a b (1 : R) : Matrix n n R) = 1 :=
    fun a b hab => ⟨by simp [transvection_mul_transvection_same a b hab],
      by simp [transvection_mul_transvection_same a b hab]⟩
  have key : ∀ (B : Matrix n n R) (i j : n), i ≠ j →
      (transvection j i (1 : R) * B * transvection j i (-1 : R) : Matrix n n R) j j =
        B j j + B i j := by
    intro B i j hij
    rw [mul_transvection_apply_of_ne _ _ _ _ hij.symm, transvection_mul_apply_same, one_mul]
  have key2 : ∀ (B : Matrix n n R) (i l : n),
      (transvection i l (1 : R) * B * transvection i l (-1 : R) : Matrix n n R) i l =
        B i l + B l l - (B i i + B l i) := by
    intro B i l
    rw [mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same]
    ring
  have off : ∀ V W : Matrix n n R, V * W = 1 → W * V = 1 → ∀ i j : n, i ≠ j →
      (V * A * W) i j = 0 := by
    intro V W hVW hWV i j hij
    obtain ⟨hT, hT'⟩ := pair j i hij.symm
    have e1 := h j (transvection j i (1 : R) * V) (W * transvection j i (-1 : R))
      (by rw [mul_assoc, ← mul_assoc V, hVW, one_mul, hT])
      (by rw [mul_assoc, ← mul_assoc (transvection j i (-1 : R)), hT', one_mul, hWV])
    have e2 : transvection j i (1 : R) * V * A * (W * transvection j i (-1 : R)) =
        transvection j i (1 : R) * (V * A * W) * transvection j i (-1 : R) := by
      simp only [mul_assoc]
    rw [e2] at e1
    have k2 : A j j = (V * A * W) j j + (V * A * W) i j :=
      e1.symm.trans (key (V * A * W) i j hij)
    linear_combination -k2 - h j V W hVW hWV
  have hA0 : ∀ i j : n, i ≠ j → A i j = 0 := by
    intro i j hij
    simpa using off 1 1 (mul_one 1) (mul_one 1) i j hij
  have hdiag : ∀ i : n, A i i = A k k := by
    intro i
    by_cases hik : i = k
    · rw [hik]
    · obtain ⟨hT, hT'⟩ := pair i k hik
      have e := (key2 A i k).symm.trans (off _ _ hT hT' i k hik)
      linear_combination -e + hA0 i k hik - hA0 k i (Ne.symm hik)
  apply hA
  refine ⟨A k k, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa [scalar_apply] using (hdiag i).symm
  · simpa [scalar_apply, hij] using (hA0 i j hij).symm

end Matrix

end
