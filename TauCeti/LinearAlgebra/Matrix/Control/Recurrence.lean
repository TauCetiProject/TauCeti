/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LinearRecurrence.SolutionShift
public import TauCeti.Algebra.LinearRecurrence.NatShift
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Shortest recurrences for Markov parameters

A realization gives a common scalar recurrence for all the matrix entries by
Cayley–Hamilton. Conversely, when there is at most one output, each column of
the response can itself serve as an initial state in the solution space of the
recurrence. The state transition is the forward shift and the output reads
the zeroth term. Transposition handles the single-input case.

Thus the least recurrence order equals the least state dimension if either
channel set is subsingleton. This includes the zero-state realization, and
the other channel set need not be finite.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Corollary 6.6.6.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {R m n p : Type*} {M : ℕ → Matrix p m R} {d : ℕ} {a : Fin d → R}

/-- **Realization from scalar recurrences with at most one output.** Use the response
to each input as an initial state in the common solution space. -/
theorem exists_mul_pow_mul_of_recurrence_of_subsingleton_output [CommSemiring R]
    [Subsingleton p] (h : ∀ k, M (k + d) = ∑ j, a j • M (k + j)) :
    ∃ (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) m R) (C : Matrix p (Fin d) R),
      ∀ k : ℕ, C * A ^ k * B = M k := by
  cases isEmpty_or_nonempty p with
  | inl hp => exact ⟨0, 0, 0, fun _ ↦ Subsingleton.elim _ _⟩
  | inr hp =>
    obtain ⟨i⟩ := hp
    let E : LinearRecurrence R := ⟨d, a⟩
    have hs (j : m) : E.IsSolution (fun k ↦ M k i j) := by
      intro k
      simpa only [E, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun D ↦ D i j) (h k)
    let u (j : m) : E.solSpace :=
      ⟨fun k ↦ M k i j, (E.is_sol_iff_mem_solSpace _).mp (hs j)⟩
    refine ⟨LinearMap.toMatrix E.basis E.basis E.solutionShift,
      of fun r j ↦ E.basis.repr (u j) r, of fun _ r ↦ (E.basis r).val 0, fun k ↦ ?_⟩
    rw [Matrix.mul_assoc]
    ext i' j
    rw [Subsingleton.elim i' i]
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec_apply_eq_sum, u] using
      E.sum_solutionShift_pow_repr k (u j)

/-- **Realization in the recurrence order.** It suffices for one of the two
channel sets to be subsingleton. The other one is arbitrary. -/
theorem exists_mul_pow_mul_of_recurrence [CommSemiring R]
    (hmp : Subsingleton m ∨ Subsingleton p) (h : ∀ k, M (k + d) = ∑ j, a j • M (k + j)) :
    ∃ (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) m R) (C : Matrix p (Fin d) R),
      ∀ k : ℕ, C * A ^ k * B = M k := by
  rcases hmp with hm | hp
  · have ht (k : ℕ) : (M (k + d))ᵀ = ∑ j, a j • (M (k + j))ᵀ := by
      rw [h, transpose_sum]
      simp only [transpose_smul]
    obtain ⟨A, B, C, hA⟩ := exists_mul_pow_mul_of_recurrence_of_subsingleton_output
      (M := fun k ↦ (M k)ᵀ) ht
    refine ⟨Aᵀ, Cᵀ, Bᵀ, fun k ↦ ?_⟩
    simpa only [transpose_mul, transpose_pow, transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose (hA k)
  · exact exists_mul_pow_mul_of_recurrence_of_subsingleton_output h

/-- **Cayley–Hamilton recurrence for Markov parameters.** This direction allows
arbitrary input and output sets and does not require minimality. -/
theorem _root_.Matrix.mul_pow_mul_recurrence_charpoly
    [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (k : ℕ) :
    C * A ^ (k + Fintype.card n) * B =
      ∑ j : Fin (Fintype.card n), -(A.charpoly.coeff j) • (C * A ^ (k + j.val) * B) := by
  nontriviality R
  have h := A.aeval_self_charpoly
  have hsum := A.charpoly_monic.as_sum
  rw [charpoly_natDegree_eq_dim, ← Fin.sum_univ_eq_sum_range] at hsum
  conv_lhs at h => rw [hsum]
  simp only [map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def,
    add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib, ← neg_smul] at h
  rw [pow_add, h]
  simp only [pow_add, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc]

variable {K : Type*} [Field K] {S : ℕ → Matrix p m K} {r : ℕ}

/-- **Least recurrence order equals McMillan degree with at most one input or
at most one output.** The coefficients are unique, and are the negatives of
the lower coefficients of every minimal state matrix's characteristic polynomial. -/
theorem isLeast_recurrence_order_of_isLeast_realization
    (hmp : Subsingleton m ∨ Subsingleton p)
    (h : IsLeast {n : ℕ | ∃ (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) m K)
      (C : Matrix p (Fin n) K), ∀ k : ℕ, C * A ^ k * B = S k} r) :
    IsLeast {d : ℕ | ∃ a : Fin d → K, ∀ k, S (k + d) = ∑ j, a j • S (k + j)} r ∧
    (∀ a b : Fin r → K, (∀ k, S (k + r) = ∑ j, a j • S (k + j)) →
      (∀ k, S (k + r) = ∑ j, b j • S (k + j)) → a = b) ∧
    ∀ (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) m K) (C : Matrix p (Fin r) K),
      (∀ k : ℕ, C * A ^ k * B = S k) →
        ∀ k, S (k + r) = ∑ j : Fin r, -(A.charpoly.coeff j) • S (k + j) := by
  have lower (d : ℕ) (a : Fin d → K) (ha : ∀ k, S (k + d) = ∑ j, a j • S (k + j)) : r ≤ d :=
    h.2 (exists_mul_pow_mul_of_recurrence hmp ha)
  have recA (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) m K) (C : Matrix p (Fin r) K)
      (hA : ∀ k : ℕ, C * A ^ k * B = S k) (k : ℕ) :
      S (k + r) = ∑ j : Fin r, -(A.charpoly.coeff j) • S (k + j) := by
    have hm := A.mul_pow_mul_recurrence_charpoly B C k
    rw [Fintype.card_fin] at hm
    simpa only [hA] using hm
  obtain ⟨A, B, C, hA⟩ := h.1
  exact ⟨⟨⟨_, recA A B C hA⟩, fun _ ⟨a, ha⟩ ↦ lower _ a ha⟩,
    fun _ _ ↦ TauCeti.eq_of_le_recurrence_order (u := S) lower, recA⟩

end TauCeti
