/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Finsupp.Lex
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Algebra.MvPolynomial.Coeff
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
  by_contra ha
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  let g : Fin (m + 1) → MvPolynomial σ R := Fin.cons a q
  have hg : ∑ i, g i ^ 2 = 0 := by simpa [g, Fin.sum_univ_succ, sq] using h
  let s := Finset.univ.biUnion fun i ↦ (g i).support
  have hs : s.Nonempty := by
    obtain ⟨b, hb⟩ := support_nonempty.2 ha
    exact ⟨b, Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, by simpa [g] using hb⟩⟩
  obtain ⟨β, hβ, hmax⟩ := s.exists_max_image toLex hs
  -- Only the largest exponent can pair with itself to reach twice that exponent.
  have hc := coeff_sum_sq_of_forall_add_eq Finset.univ g (β := β) (by
    intro i hi u hu v hv he
    have hu' := hmax u (Finset.mem_biUnion.2 ⟨i, hi, hu⟩)
    have hv' := hmax v (Finset.mem_biUnion.2 ⟨i, hi, hv⟩)
    have he' : toLex u + toLex v = toLex β + toLex β := congrArg toLex he
    have huβ : u = β := toLex.injective (hu'.eq_or_lt.resolve_right fun hlt ↦
      (add_lt_add_of_lt_of_le hlt hv').ne he')
    exact ⟨huβ, add_left_cancel (huβ ▸ he : β + v = β + β)⟩)
  obtain ⟨j, hj, hjβ⟩ := Finset.mem_biUnion.1 hβ
  rw [hg, AddMonoidAlgebra.coeff_zero, ← Finset.add_sum_erase _ _ hj, sq] at hc
  exact (mem_support_iff.1 hjβ) (IsFormallyReal.eq_zero_of_mul_self_add
    (.sum_sq _ _) hc.symm)

end MvPolynomial
