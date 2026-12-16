/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Paths from a nonzero minor of a matrix power

A nonzero minor of a power gives paths through the nonzero entries, with distinct vertices
at each fixed time. For a matrix supported on covers of a graded order, paths starting in
a common grade are pairwise disjoint saturated chains.
-/

public section

namespace Matrix

/-- A nonzero minor of `A ^ n` gives paths of length `n` from its columns to its rows,
up to permutation. Each time slice is injective. The entry `A y x` weights the step
from `x` to `y`. -/
theorem exists_embedding_of_det_submatrix_pow_ne_zero
    {α ι R : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : Matrix α α R} {n : ℕ} {r c : ι → α} (h : ((A ^ n).submatrix r c).det ≠ 0) :
    ∃ (p : ℕ → ι ↪ α) (σ : Equiv.Perm ι), (∀ x, p 0 x = c (σ x)) ∧
      (∀ x, p n x = r x) ∧ ∀ t < n, ∀ x, A (p (t + 1) x) (p t x) ≠ 0 := by
  induction n generalizing r with
  | zero =>
    obtain ⟨σ, hσ⟩ := exists_perm_forall_ne_zero_of_det_ne_zero h
    refine ⟨fun _ ↦ ⟨r, injective_row_indices_of_det_submatrix_ne_zero h⟩, σ.symm,
      fun x ↦ ?_, fun _ ↦ rfl, by simp⟩
    by_contra hn
    apply hσ (σ.symm x)
    rw [pow_zero, submatrix_apply, Equiv.apply_symm_apply]
    exact one_apply_ne hn
  | succ n ih =>
    have hr := injective_row_indices_of_det_submatrix_ne_zero h
    -- Expand just the last step. Repeated intermediate vertices kill the remaining minor.
    rw [pow_succ', submatrix_mul A _ r id c Function.bijective_id] at h
    obtain ⟨f, hf, hd⟩ := exists_det_submatrix_ne_zero_of_det_mul_ne_zero h
    simp only [submatrix_submatrix, Function.id_comp, Function.comp_id] at hd
    obtain ⟨p, σ, hp, he, hs⟩ := ih hd
    refine ⟨fun t ↦ if t ≤ n then p t else ⟨r, hr⟩, σ, by simpa using hp, by simp, ?_⟩
    intro t ht x
    rcases (Nat.lt_succ_iff.mp ht).lt_or_eq with hlt | rfl
    · simp only [ite_eq_left hlt.le, ite_eq_left (Nat.succ_le_of_lt hlt)]
      exact hs t hlt x
    · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, he]
      exact hf x

end Matrix
