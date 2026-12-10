/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.GroupTheory.Perm.Poincare
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# The Poincaré polynomial of the symmetric group at `v²`

The length generating function of the symmetric group, evaluated at `v²`, is the symmetric
quantum factorial up to a power of `v`:
`∑_{w ∈ Sₙ} v^(2ℓ(w)) = v^(n(n-1)/2) [n]_v!` in `ℤ[v, v⁻¹]`. The exponent `n(n-1)/2` is the
length of the longest permutation, and dividing by `v^(n(n-1)/2)` makes the generating function
invariant under `v ↦ v⁻¹`. This is the graded rank of polynomials over symmetric polynomials
when the variables have degree two, and the normalization of graded dimensions of nilHecke and
quiver Hecke algebras.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 7.1.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

/-- Multiplying the quantum integer by `v^(n-1)` gives the finite geometric sum in `v²`:
`v^(n-1) [n]_v = 1 + v² + ⋯ + v^(2(n-1))`, with the empty sum at `n = 0`. -/
theorem T_mul_laurentQuantumInteger_natCast (n : ℕ) :
    T ((n : ℤ) - 1) * laurentQuantumInteger n = ∑ j ∈ range n, T (2 * (j : ℤ)) := by
  rw [laurentQuantumInteger_natCast_eq_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← T_add]
  ring_nf

/-- The Gaussian quantum factorial at `v²` equals the symmetric Laurent quantum factorial
multiplied by `v^(n(n-1)/2)`. -/
theorem qFactorial_T_two_eq_T_mul_laurentQuantumFactorial (n : ℕ) :
    qFactorial (T 2 : ℤ[T;T⁻¹]) n =
      T (n.choose 2 : ℤ) * laurentQuantumFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (T ((n + 1).choose 2 : ℤ) : ℤ[T;T⁻¹]) =
        T (n.choose 2 : ℤ) * T (((n + 1 : ℕ) : ℤ) - 1) := by
      simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right, T_add, mul_comm]
    rw [qFactorial_succ, ih]
    simp only [T_pow, mul_comm _ (2 : ℤ)]
    rw [← T_mul_laurentQuantumInteger_natCast,
      laurentQuantumFactorial_succ, h]
    ac_rfl

/-- **The Poincaré polynomial of `Sₙ` at `v²`**: the length generating function of the symmetric
group in `ℤ[v, v⁻¹]` is `∑_{w ∈ Sₙ} v^(2ℓ(w)) = v^(n(n-1)/2) [n]_v!`. -/
theorem sum_T_two_mul_permCoxeterSystem_length (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (T (2 * ((permCoxeterSystem n).length σ : ℤ)) : ℤ[T;T⁻¹]) =
      T (n.choose 2 : ℤ) * laurentQuantumFactorial n := by
  rw [← qFactorial_T_two_eq_T_mul_laurentQuantumFactorial, qFactorial_eq_prod_Icc]
  simpa only [T_pow, mul_comm _ (2 : ℤ)] using
    sum_pow_permCoxeterSystem_length (T 2 : ℤ[T;T⁻¹]) n

end TauCeti
