/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# Polynomial rings over formally real rings

Polynomials in any set of variables over a formally real commutative semiring form a formally real
semiring.
-/

public section

namespace MvPolynomial

/-- Polynomials in any set of variables over a formally real commutative semiring form a formally
real semiring. -/
instance {σ R : Type*} [CommSemiring R] [IsFormallyReal R] : IsFormallyReal (MvPolynomial σ R) := by
  refine .of_eq_zero_of_mul_self_add fun {s a} hs h ↦ ?_
  obtain ⟨m, q, rfl⟩ := TauCeti.isSumSq_iff_exists_eq_sum_sq.1 hs
  -- The degree bound for sums of squares shows that `a` is constant.
  have hdeg := two_mul_totalDegree_le_totalDegree_sum_sq Finset.univ
    (Fin.cons a q : Fin (m + 1) → MvPolynomial σ R) (Finset.mem_univ 0)
  rw [Fin.sum_univ_succ] at hdeg
  simp only [Fin.cons_zero, Fin.cons_succ, sq a, h, totalDegree_zero] at hdeg
  have ha := totalDegree_eq_zero_iff_eq_C.1 (by omega : a.totalDegree = 0)
  -- Its constant coefficient vanishes, as `R` is formally real.
  have h0 := IsFormallyReal.eq_zero_of_mul_self_add (a := constantCoeff a)
    (hs.map (constantCoeff (σ := σ) (R := R))) <| by
    rw [← map_mul, ← map_add, h, map_zero]
  rw [ha, ← constantCoeff_eq, h0, C_0]

end MvPolynomial
