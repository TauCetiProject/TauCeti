/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LinearRecurrence.NatShift
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Recurrence
public import TauCeti.LinearAlgebra.Matrix.Control.Realization
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Shortest recurrences for Markov parameters

The Markov parameters of a realization `(A, B, C)` are the matrices `M k = C * A ^ k * B`.
By Cayley–Hamilton, their entries satisfy a common scalar recurrence.

Conversely, an order-`d` recurrence gives an observability form on `Fin d × p`, where
`p` indexes the outputs. With exactly one output, reindexing the states along
`Fin d × p ≃ Fin d` gives a realization of dimension `d`. With no outputs, the response
matrices have no rows, so the zero matrices work in every dimension. Both constructions
work over any semiring. Over a commutative semiring, transposition also handles one input
or no inputs.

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

private theorem exists_mul_pow_mul_of_recurrence_of_subsingleton_output [Semiring R]
    [Subsingleton p] (h : IsRecursion M d a) :
    ∃ (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) m R) (C : Matrix p (Fin d) R),
      IsRealization M A B C := by
  rcases isEmpty_or_nonempty p with hp | hp
  · exact ⟨0, 0, 0, isRealization_iff.mpr fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨i⟩ := hp
  let : Unique p := uniqueOfSubsingleton i
  let e := Equiv.prodUnique (Fin d) p
  let A := observabilityFormState p a
  let B := observabilityFormInput M d
  let C := observabilityFormOutput (R := R) p d
  refine ⟨reindexRingEquiv R e A, B.submatrix e.symm id, C.submatrix id e.symm, ?_⟩
  rw [isRealization_iff]
  intro k
  rw [← map_pow, coe_reindexRingEquiv, reindex_apply, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_id_id]
  exact isRealization_iff.mp (isRealization_observabilityForm h) k

/-- **Realization in the recurrence order.** It suffices for one of the two
channel sets to be subsingleton. The other one is arbitrary. -/
theorem exists_mul_pow_mul_of_recurrence [CommSemiring R]
    (hmp : Subsingleton m ∨ Subsingleton p) (h : ∀ k, M (k + d) = ∑ j, a j • M (k + j)) :
    ∃ (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) m R) (C : Matrix p (Fin d) R),
      ∀ k : ℕ, C * A ^ k * B = M k := by
  have hr : IsRecursion M d a := isRecursion_iff.mpr h
  rcases hmp with hm | hp
  · obtain ⟨A, B, C, hA⟩ := exists_mul_pow_mul_of_recurrence_of_subsingleton_output hr.transpose
    refine ⟨Aᵀ, Cᵀ, Bᵀ, ?_⟩
    simpa only [transpose_transpose] using isRealization_iff.mp hA.transpose
  · obtain ⟨A, B, C, hA⟩ := exists_mul_pow_mul_of_recurrence_of_subsingleton_output hr
    exact ⟨A, B, C, isRealization_iff.mp hA⟩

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
