/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LinearRecurrence.SolutionShift
public import TauCeti.Algebra.LinearRecurrence.NatShift
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Recurrence

/-!
# Shortest recurrences for Markov parameters

The Markov parameters of a realization `(A, B, C)` are the matrices `M k = C * A ^ k * B`.
By Cayley–Hamilton, their entries satisfy a common scalar recurrence.

Conversely, with exactly one output, each input gives a scalar
response sequence that serves as an initial state in the solution space of the
recurrence. The state transition shifts the sequence forward and the output reads
its zeroth term. With no outputs, the response matrices have no rows, so the
zero matrices give a realization of any prescribed dimension. Transposition
handles the cases of one input or no inputs.

## Main results

Assume there is at most one input or at most one output. The other channel set may
be infinite, and the state dimension may be zero.

* `TauCeti.exists_mul_pow_mul_of_recurrence`: over a commutative semiring, a common scalar
  recurrence of order `d` for a matrix sequence gives a realization with `d` states.
* `TauCeti.isLeast_recurrence_order_of_isLeast_realization`: over a field, suppose the
  sequence has a realization of least state dimension `r`. Then `r` is the least recurrence
  order, the coefficients at order `r` are unique, and they are the negatives of the
  coefficients of degrees below `r` in the characteristic polynomial of every minimal
  state matrix.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Corollary 6.6.6.
-/

public section

open Matrix

namespace TauCeti

variable {R m p : Type*} {M : ℕ → Matrix p m R} {d : ℕ} {a : Fin d → R}

/-- With at most one output and any set of inputs, a matrix sequence `M` satisfying a common
recurrence of order `d` has a realization `C * A ^ k * B = M k` with `d` states. -/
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
