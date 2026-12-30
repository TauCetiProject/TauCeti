/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums of squares: finite families and quotients

Mathlib defines the sums of squares of a semiring by the inductive predicate `IsSumSq`. This file
records the equivalent description by finite families: `s` is a sum of squares exactly when
`s = ∑_{i < m} qᵢ²` for some `m` and some `q₀, …, q_{m-1}`
(`TauCeti.isSumSq_iff_exists_eq_sum_sq`).
Statements that inspect the individual squares, such as the restrictions on their exponents when
`s` is a polynomial, start from this family.

A sum of squares may be padded with zeros, so a sum of `m` squares is a sum of `n` squares for every
`n ≥ m` (`TauCeti.exists_sum_sq_eq_sum_sq_of_card_le`).

Over a field, a nonzero family of `m + 1` elements whose squares sum to zero gives a representation
of `-1` by `m` squares (`TauCeti.exists_neg_one_eq_sum_sq_of_sum_sq_eq_zero`).

In a semifield, `a / b` is a sum of squares exactly when `a * b` is one
(`TauCeti.isSumSq_div_iff_isSumSq_mul`).
-/

public section

namespace TauCeti

/-- An element of a semiring is a sum of squares exactly when it is the sum of the squares of a
finite family `q : Fin m → R`. -/
theorem isSumSq_iff_exists_eq_sum_sq {R : Type*} [Semiring R] {s : R} :
    IsSumSq s ↔ ∃ (m : ℕ) (q : Fin m → R), s = ∑ i, q i ^ 2 := by
  refine ⟨fun hs ↦ ?_, fun ⟨m, q, hs⟩ ↦ ?_⟩
  · induction hs with
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | sq_add a _ ih =>
      obtain ⟨m, q, rfl⟩ := ih
      exact ⟨m + 1, Fin.cons a q, by simp [Fin.sum_univ_succ, sq]⟩
  · simpa only [hs, sq] using IsSumSq.sum_mul_self Finset.univ q

/-- A sum of squares indexed by a finite type is a sum of squares indexed by every finite type with
at least as many elements. -/
theorem exists_sum_sq_eq_sum_sq_of_card_le {R ι κ : Type*} [Semiring R] [Fintype ι] [Fintype κ]
    (h : Fintype.card ι ≤ Fintype.card κ) (v : ι → R) :
    ∃ w : κ → R, ∑ i, v i ^ 2 = ∑ j, w j ^ 2 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨Function.extend e v 0, Fintype.sum_of_injective e e.injective _ _ (fun j hj ↦ ?_)
    fun i ↦ by rw [e.injective.extend_apply]⟩
  rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_pow two_ne_zero]

/-- Scaling a vanishing sum of squares so that the coordinate at `j` becomes one gives an
additive inverse of one from the remaining squares. -/
theorem one_add_mul_sum_sq_erase_eq_zero {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] {x : ι → R} (hx : ∑ i, x i ^ 2 = 0) {j : ι} {c : R} (hc : c * x j = 1) :
    1 + c ^ 2 * ∑ i ∈ Finset.univ.erase j, x i ^ 2 = 0 := by
  have h1 : c ^ 2 * x j ^ 2 = 1 := by rw [← mul_pow, hc, one_pow]
  rw [← h1, ← mul_add, Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ j),
    hx, mul_zero]

/-- A nonzero family of `m + 1` elements of a field whose squares sum to zero gives a
representation of `-1` as a sum of `m` squares. -/
theorem exists_neg_one_eq_sum_sq_of_sum_sq_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    {x : Option ι → F} (hx : ∑ i, x i ^ 2 = 0) (hx0 : x ≠ 0) :
    ∃ w : ι → F, -1 = ∑ i, w i ^ 2 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
  rw [Pi.zero_apply] at hj
  let y := x ∘ Equiv.swap none j
  have hy : ∑ i, y i ^ 2 = 0 := (Equiv.sum_comp (Equiv.swap none j) (fun i ↦ x i ^ 2)).trans hx
  have h1 := one_add_mul_sum_sq_erase_eq_zero hy (j := none) (c := (x j)⁻¹)
    (by simp [y, hj])
  have hsum : ∑ i ∈ Finset.univ.erase none, y i ^ 2 = ∑ i, y (some i) ^ 2 := by
    apply add_left_cancel (a := y none ^ 2)
    rw [Finset.add_sum_erase _ (fun i ↦ y i ^ 2) (Finset.mem_univ none),
      Fintype.sum_option]
  refine ⟨fun i ↦ (x j)⁻¹ * y (some i), ?_⟩
  simp only [mul_pow, ← Finset.mul_sum, ← hsum]
  exact neg_eq_of_add_eq_zero_right h1

/-- In a semifield, a quotient `a / b` is a sum of squares exactly when the product `a * b` is one.
For `b = 0` both are `0`. -/
theorem isSumSq_div_iff_isSumSq_mul {K : Type*} [Semifield K] {a b : K} :
    IsSumSq (a / b) ↔ IsSumSq (a * b) := by
  -- Multiplication by the square `x * x` turns `a * x⁻¹` into `a * x`. Take `x = b` and `x = b⁻¹`.
  have key {x : K} (h : IsSumSq (a * x⁻¹)) : IsSumSq (a * x) := by
    have hx := h.mul (.mul_self x)
    rwa [mul_assoc, ← mul_assoc x⁻¹, inv_mul_mul_self] at hx
  rw [div_eq_mul_inv]
  exact ⟨key, fun h ↦ key (by rwa [inv_inv])⟩

end TauCeti
