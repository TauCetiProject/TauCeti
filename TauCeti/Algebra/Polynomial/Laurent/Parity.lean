/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.MonoidAlgebra.Grading
public import Mathlib.Data.ZMod.Basic

/-!
# The parity grading of Laurent polynomials

The Laurent polynomials whose exponents all have parity `q ∈ ZMod 2` form the graded piece
`AddMonoidAlgebra.gradeBy R (Int.castAddHom (ZMod 2)) q` of `R[T;T⁻¹]`. A product of `n` factors
`a T^d − b T^(−d)` has parity `n d` (`LaurentPolynomial.prod_range_mem_gradeBy_castAddHom`).
-/

public section

open Finset

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

theorem T_mem_gradeBy_castAddHom (e : ℤ) :
    (T e : R[T;T⁻¹]) ∈ AddMonoidAlgebra.gradeBy R (Int.castAddHom (ZMod 2)) (e : ZMod 2) :=
  AddMonoidAlgebra.single_mem_gradeBy _ e 1

/-- A product of `n` factors `a_s T^d − b_s T^(−d)` has exponents of parity `n d`. -/
theorem prod_range_mem_gradeBy_castAddHom (d : ℤ) (a b : ℕ → R) (n : ℕ) :
    ∏ s ∈ range n, (C (a s) * T d - C (b s) * T (-d)) ∈
      AddMonoidAlgebra.gradeBy R (Int.castAddHom (ZMod 2)) ((n : ZMod 2) * d) := by
  have h := SetLike.prod_mem_graded (AddMonoidAlgebra.gradeBy R (Int.castAddHom (ZMod 2)))
    (fun _ => (d : ZMod 2)) (fun s => C (a s) * T d - C (b s) * T (-d)) (F := range n) fun s _ => by
      refine sub_mem ?_ ?_ <;> rw [← smul_eq_C_mul] <;> refine Submodule.smul_mem _ _ ?_
      · exact T_mem_gradeBy_castAddHom d
      · have h := T_mem_gradeBy_castAddHom (R := R) (-d)
        rwa [Int.cast_neg, ZMod.neg_eq_self_mod_two] at h
  simpa [nsmul_eq_mul] using h

end LaurentPolynomial
