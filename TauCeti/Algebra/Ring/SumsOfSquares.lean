/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Pi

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

The squares of a linear combination of two families are summed in `TauCeti.sum_mul_add_mul_sq`. If
`∑ i, xᵢ² = 0` and `2 * xⱼ` is a unit for some `j`, then every element of the commutative semiring
is a sum of squares indexed by the same family (`TauCeti.exists_eq_sum_sq_of_sum_sq_eq_zero`).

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

/-- The sum of the squares of the linear combination `a uᵢ + b vᵢ` of two finite families. -/
theorem sum_mul_add_mul_sq {R ι : Type*} [CommSemiring R] [Fintype ι] (a b : R) (u v : ι → R) :
    ∑ i, (a * u i + b * v i) ^ 2 =
      a ^ 2 * ∑ i, u i ^ 2 + 2 * a * b * ∑ i, u i * v i + b ^ 2 * ∑ i, v i ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Scaling a vanishing sum of squares so that the coordinate at `j` becomes one gives an
additive inverse of one from the remaining squares. -/
theorem one_add_mul_sum_sq_erase_eq_zero {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] {x : ι → R} (hx : ∑ i, x i ^ 2 = 0) {j : ι} {c : R} (hc : c * x j = 1) :
    1 + c ^ 2 * ∑ i ∈ Finset.univ.erase j, x i ^ 2 = 0 := by
  have h1 : c ^ 2 * x j ^ 2 = 1 := by rw [← mul_pow, hc, one_pow]
  rw [← h1, ← mul_add, Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ j),
    hx, mul_zero]

/-- If a sum of squares `∑ i, xᵢ²` vanishes in a commutative semiring and `2 * xⱼ` is a unit for
some `j`, then every element of the semiring is a sum of squares indexed by the same finite type. -/
theorem exists_eq_sum_sq_of_sum_sq_eq_zero {R ι : Type*} [CommSemiring R] [Fintype ι] {x : ι → R}
    (hx : ∑ i, x i ^ 2 = 0) {j : ι} (hj : IsUnit (2 * x j)) (a : R) :
    ∃ v : ι → R, a = ∑ i, v i ^ 2 := by
  classical
  -- `-1 = m` with `m = (2c)² ∑_{i ≠ j} xᵢ²`, where `c` is the inverse of `2 xⱼ`
  set c : R := ↑hj.unit⁻¹
  have hc : 2 * x j * c = 1 := hj.mul_val_inv
  set m : R := (2 * c) ^ 2 * ∑ i ∈ Finset.univ.erase j, x i ^ 2
  have hm : 1 + m = 0 :=
    one_add_mul_sum_sq_erase_eq_zero hx (j := j) (c := 2 * c) (by rwa [mul_right_comm])
  refine ⟨fun i ↦ c * (a + m) * x i + (Pi.single j 1 : ι → R) i, ?_⟩
  rw [Fintype.sum_add_pi_single_sq]
  simp only [mul_pow, ← Finset.mul_sum, hx]
  calc a = a + (1 + m) := by rw [hm, add_zero]
    _ = 2 * x j * c * (a + m) + 1 := by rw [hc]; ring
    _ = _ := by ring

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
