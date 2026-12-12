/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Poincare.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.Algebra.Ring.QPochhammer.Basic

/-!
# The symmetric-group Poincaré polynomial as a Laurent quantum factorial

At the square of the Laurent variable, the geometric-product formula is the quantum factorial
multiplied by the monomial of degree `n.choose 2`. This gives the Laurent normalization
used for graded ranks in type A.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

/-- **The Poincaré polynomial of `Sₙ` at `q²`**: the length generating function of the symmetric
group in `ℤ[q, q⁻¹]` is `∑_(w ∈ Sₙ) q^(2ℓ(w)) = q^(n(n-1)/2) [n]_q!`. -/
theorem sum_T_two_mul_permCoxeterSystem_length (n : ℕ) :
    ∑ w : Equiv.Perm (Fin n), (T (2 * ((permCoxeterSystem n).length w : ℤ)) : ℤ[T;T⁻¹]) =
      T (n.choose 2 : ℤ) * laurentQuantumFactorial n := by
  have hfactor (d : ℕ) :
      (∑ j ∈ range (d + 1), (T 2 : ℤ[T;T⁻¹]) ^ j) =
        T (d : ℤ) * laurentQuantumInteger (d + 1) := by
    rw [← Nat.cast_add_one, laurentQuantumInteger_natCast_eq_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [T_pow, ← T_add]
    congr 1
    push_cast
    ring
  have hprod : qFactorial (T 2 : ℤ[T;T⁻¹]) n =
      T (n.choose 2 : ℤ) * laurentQuantumFactorial n := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [qFactorial_succ, ih, hfactor, laurentQuantumFactorial_succ,
        Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, T_add]
      ring
  simpa [T_pow, mul_comm _ (2 : ℤ)] using
    ((sum_pow_permCoxeterSystem_length (T 2 : ℤ[T;T⁻¹]) n).trans
      (qFactorial_eq_prod_Icc _ n).symm).trans hprod

end TauCeti
