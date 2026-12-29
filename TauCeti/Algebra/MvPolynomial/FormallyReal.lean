/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PurelyTranscendental
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# Polynomial rings over formally real rings

Polynomials in any set of variables over a formally real commutative semiring form a formally real
semiring. Together with preservation under localization, this gives formal reality of
rational function fields over formally real domains.
-/

public section

namespace MvPolynomial

/-- Polynomials in any set of variables over a formally real commutative semiring form a formally
real semiring. -/
instance {σ R : Type*} [CommSemiring R] [IsFormallyReal R] : IsFormallyReal (MvPolynomial σ R) := by
  refine .of_eq_zero_of_mul_self_add fun {s a} hs h ↦ ?_
  obtain ⟨m, q, rfl⟩ := TauCeti.isSumSq_iff_exists_eq_sum_sq.1 hs
  classical
  let g : Fin (m + 1) → MvPolynomial σ R := Fin.cons a q
  have hg : ∑ i, g i ^ 2 = 0 := by simpa [g, Fin.sum_univ_succ, sq] using h
  have hf : (∑ i : Fin (m + 1), (X i : MvPolynomial _ R) ^ 2).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ 2 fun i _ ↦ isHomogeneous_X_pow i 2
  have ha := (hf.anisotropic_map_algebraMap_mvPolynomial_iff (τ := σ)).2 (by
    refine anisotropic_iff.mpr fun x hx ↦ ?_
    simp only [map_sum, map_pow, eval_X] at hx
    funext j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sq] at hx
    exact IsFormallyReal.eq_zero_of_mul_self_add (.sum_sq _ _) hx)
  have hz := anisotropic_iff.mp ha g (by simpa only [map_sum, map_pow, map_X, eval_X] using hg)
  simpa [g] using congrFun hz 0

end MvPolynomial
