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

* `TauCeti.IsRealization.isRecursion_charpoly`: over a commutative ring, the characteristic
  polynomial gives a recursion for every realization, with arbitrary input and output sets.
* `TauCeti.exists_mul_pow_mul_of_recurrence_of_subsingleton_output`: over any semiring,
  a recursion of order `d` gives a realization with `d` states if there is at most one output.
* `TauCeti.exists_mul_pow_mul_of_recurrence`: over a commutative semiring, it suffices to
  have at most one input or at most one output. The other channel set may be infinite.
* `TauCeti.isLeast_recurrence_order_and_charpoly`: under the same channel restriction over
  a commutative ring, the least state dimension is the least recurrence order. Each minimal
  state matrix supplies coefficients at that order via its characteristic polynomial.
* `TauCeti.isLeast_recurrence_order_of_isLeast_realization`: over a field, these coefficients
  are unique.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Corollary 6.6.6.
-/

public section

open Matrix

namespace TauCeti

variable {R m p : Type*} {M : ℕ → Matrix p m R} {d : ℕ} {a : Fin d → R}

/-- Every realization gives a recursion of order the number of states. The coefficients
are the negatives of the nonleading coefficients of the state matrix's characteristic
polynomial. Neither channel set needs to be finite. -/
theorem IsRealization.isRecursion_charpoly [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R} (h : IsRealization M A B C) :
    IsRecursion M (Fintype.card n) fun j ↦ -(A.charpoly.coeff j) := by
  rw [isRecursion_iff]
  intro k
  simpa only [isRealization_iff.mp h] using A.mul_pow_mul_recurrence_charpoly B C k

/-- With at most one output, an order-`d` recursion gives a realization on `Fin d`
over any semiring, even for infinitely many inputs. -/
theorem exists_mul_pow_mul_of_recurrence_of_subsingleton_output [Semiring R]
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
    (hmp : Subsingleton m ∨ Subsingleton p) (h : IsRecursion M d a) :
    ∃ (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) m R) (C : Matrix p (Fin d) R),
      IsRealization M A B C := by
  rcases hmp with hm | hp
  · obtain ⟨A, B, C, hA⟩ := exists_mul_pow_mul_of_recurrence_of_subsingleton_output h.transpose
    refine ⟨Aᵀ, Cᵀ, Bᵀ, ?_⟩
    simpa only [transpose_transpose] using hA.transpose
  · exact exists_mul_pow_mul_of_recurrence_of_subsingleton_output h

/-- Over a commutative ring, if there is at most one input or at most one output, the
least state dimension `r` is the least recurrence order. The characteristic polynomial of
every `r`-state realization supplies coefficients at that order. -/
theorem isLeast_recurrence_order_and_charpoly [CommRing R] {r : ℕ}
    (hmp : Subsingleton m ∨ Subsingleton p)
    (h : IsLeast {n : ℕ | ∃ (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) m R)
      (C : Matrix p (Fin n) R), IsRealization M A B C} r) :
    IsLeast {d : ℕ | ∃ a : Fin d → R, IsRecursion M d a} r ∧
    ∀ (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) m R) (C : Matrix p (Fin r) R),
      IsRealization M A B C → IsRecursion M r fun j ↦ -(A.charpoly.coeff j) := by
  have recA (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) m R) (C : Matrix p (Fin r) R)
      (hA : IsRealization M A B C) : IsRecursion M r fun j ↦ -(A.charpoly.coeff j) := by
    have hrec := hA.isRecursion_charpoly
    rw [Fintype.card_fin] at hrec
    exact hrec
  obtain ⟨A, B, C, hA⟩ := h.1
  refine ⟨⟨⟨_, recA A B C hA⟩, ?_⟩, recA⟩
  exact fun _ ⟨_, ha⟩ ↦ h.2 (exists_mul_pow_mul_of_recurrence hmp ha)

variable {K : Type*} [Field K] {S : ℕ → Matrix p m K} {r : ℕ}

/-- **Least recurrence order equals McMillan degree with at most one input or
at most one output.** Over a field the coefficients are unique, and are the negatives of
the lower coefficients of every minimal state matrix's characteristic polynomial. -/
theorem isLeast_recurrence_order_of_isLeast_realization
    (hmp : Subsingleton m ∨ Subsingleton p)
    (h : IsLeast {n : ℕ | ∃ (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) m K)
      (C : Matrix p (Fin n) K), IsRealization S A B C} r) :
    IsLeast {d : ℕ | ∃ a : Fin d → K, IsRecursion S d a} r ∧
    (∀ a b : Fin r → K, IsRecursion S r a → IsRecursion S r b → a = b) ∧
    ∀ (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) m K) (C : Matrix p (Fin r) K),
      IsRealization S A B C → IsRecursion S r fun j ↦ -(A.charpoly.coeff j) := by
  obtain ⟨hmin, hchar⟩ := isLeast_recurrence_order_and_charpoly hmp h
  refine ⟨hmin, ?_, hchar⟩
  intro a b ha hb
  exact eq_of_le_recurrence_order (u := S) (fun _ c hc ↦ hmin.2 ⟨c, isRecursion_iff.mpr hc⟩)
    (isRecursion_iff.mp ha) (isRecursion_iff.mp hb)

end TauCeti
