/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Shift
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# One-sided subshifts of finite type with irreducible or primitive transition matrix

Let `M` be the transition matrix of a relation `A`, and `σ` the shift of the one-sided subshift of
finite type `sftOneSided A`.

If `M` is irreducible, every symbol has a successor (`TauCeti.exists_rel_of_isIrreducible`), so
`sftOneSided A` is nonempty over a nonempty alphabet
(`TauCeti.nonempty_sftOneSided_of_isIrreducible`), and every symbol has a predecessor
(`TauCeti.exists_rel_pred_of_isIrreducible`), so `σ` is surjective
(`TauCeti.sftShift_surjective_of_isIrreducible`).

Let the alphabet be finite. If the entry `(i, x 0)` of `M ^ n` is nonzero, then `x` has a preimage
under `σ^n` whose first symbol is `i` (`TauCeti.exists_sftShift_iterate_eq_of_pow_ne_zero`). If the
entry `(z k, x 0)` of `M ^ m` is nonzero, then `x` has a preimage under `σ^(m + k)` that agrees with
`z` on the coordinates `0, …, k` (`TauCeti.exists_sftShift_iterate_add_eq_of_pow_ne_zero`). Hence,
if `M` is primitive, there is an `N` such that for every `k` and all points `x` and `z` some
preimage of `x` under `σ^(N + k)` agrees with `z` on the coordinates `0, …, k`
(`TauCeti.exists_forall_exists_sftShift_iterate_eq`). So the fibres of the iterates of `σ` come
close to every point, at a rate that does not depend on the base point.
-/

public section

namespace TauCeti

variable {α : Type*} {A : α → α → Bool}

/-- If the transition matrix is irreducible, every symbol has a successor. -/
theorem exists_rel_of_isIrreducible (hA : (sftTransitionMatrix ℝ A).IsIrreducible) (i : α) :
    ∃ j, A i j := by
  obtain ⟨j, hj, -⟩ := Relation.TransGen.head'_iff.1
    ((Matrix.isIrreducible_iff_forall_transGen hA.nonneg).1 hA i i)
  exact ⟨j, by_contra fun hij ↦ by simp [hij] at hj⟩

/-- If the transition matrix is irreducible, every symbol has a predecessor. -/
theorem exists_rel_pred_of_isIrreducible (hA : (sftTransitionMatrix ℝ A).IsIrreducible) (j : α) :
    ∃ i, A i j := by
  obtain ⟨i, -, hi⟩ := Relation.TransGen.tail'_iff.1
    ((Matrix.isIrreducible_iff_forall_transGen hA.nonneg).1 hA j j)
  exact ⟨i, by_contra fun hij ↦ by simp [hij] at hi⟩

/-- A one-sided subshift of finite type with irreducible transition matrix, over a nonempty
alphabet, is nonempty. -/
theorem nonempty_sftOneSided_of_isIrreducible [Nonempty α]
    (hA : (sftTransitionMatrix ℝ A).IsIrreducible) : Nonempty (sftOneSided A) := by
  obtain ⟨x, hx, -⟩ := exists_mem_sftOneSided_of_admissible (exists_rel_of_isIrreducible hA)
    (n := 0) (w := fun _ ↦ Classical.arbitrary α) fun k ↦ k.elim0
  exact ⟨x, hx⟩

/-- If the transition matrix is irreducible, the shift of the one-sided subshift of finite type is
surjective. -/
theorem sftShift_surjective_of_isIrreducible (hA : (sftTransitionMatrix ℝ A).IsIrreducible) :
    Function.Surjective (sftShift A) :=
  sftShift_surjective (exists_rel_pred_of_isIrreducible hA)

variable [Fintype α] [DecidableEq α]

/-- If the entry `(i, x 0)` of the `n`-th power of the transition matrix is nonzero, then `x` has a
preimage under the `n`-th iterate of the shift whose first symbol is `i`. -/
theorem exists_sftShift_iterate_eq_of_pow_ne_zero {R : Type*} [Semiring R] {n : ℕ} {i : α}
    {x : sftOneSided A} (h : (sftTransitionMatrix R A ^ n) i (x.val 0) ≠ 0) :
    ∃ y : sftOneSided A, (sftShift A)^[n] y = x ∧ y.val 0 = i := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    exact ⟨x, rfl, (of_not_not fun hi ↦ h (ite_eq_right (Ne.symm hi)))⟩
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, hy, rfl⟩ := ih (right_ne_zero_of_mul hj)
    have hi : A i (y.val 0) := by
      by_contra hi
      exact left_ne_zero_of_mul hj (by simp [hi])
    exact ⟨sftCons i y hi, by rw [Function.iterate_succ_apply, sftShift_sftCons, hy], by simp⟩

/-- If the entry `(z k, x 0)` of the `m`-th power of the transition matrix is nonzero, then `x` has
a preimage under the `(m + k)`-th iterate of the shift that agrees with `z` on the coordinates
`0, …, k`. -/
theorem exists_sftShift_iterate_add_eq_of_pow_ne_zero {R : Type*} [Semiring R] {m k : ℕ}
    {x z : sftOneSided A} (h : (sftTransitionMatrix R A ^ m) (z.val k) (x.val 0) ≠ 0) :
    ∃ y : sftOneSided A, (sftShift A)^[m + k] y = x ∧ ∀ i ≤ k, y.val i = z.val i := by
  obtain ⟨y, hy, hyz⟩ := exists_sftShift_iterate_eq_of_pow_ne_zero h
  refine ⟨sftSplice k z y hyz.symm, ?_, fun i hi ↦ ?_⟩
  · rw [Function.iterate_add_apply, sftShift_iterate_sftSplice, hy]
  · rcases hi.lt_or_eq with hi | rfl
    · exact sftSplice_apply_of_lt _ hi
    · simpa [hyz] using sftSplice_apply_add hyz.symm 0

/-- **Uniform mixing.** If the transition matrix is primitive, there is an `N` such that, for every
`k` and all points `x` and `z`, some preimage of `x` under the `(N + k)`-th iterate of the shift
agrees with `z` on the coordinates `0, …, k`. -/
theorem exists_forall_exists_sftShift_iterate_eq
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) :
    ∃ N, ∀ (k : ℕ) (x z : sftOneSided A), ∃ y : sftOneSided A,
      (sftShift A)^[N + k] y = x ∧ ∀ i ≤ k, y.val i = z.val i := by
  obtain ⟨-, N, -, hpos⟩ := hA
  exact ⟨N, fun k x z ↦
    exists_sftShift_iterate_add_eq_of_pow_ne_zero (hpos (z.val k) (x.val 0)).ne'⟩

end TauCeti
