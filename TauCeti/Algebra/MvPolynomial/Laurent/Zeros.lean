/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.BKKNondegenerate
public import TauCeti.Algebra.MvPolynomial.Laurent.Branch
public import TauCeti.Algebra.MvPolynomial.Laurent.TorusMultiplicity
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.FunctionField.Specialization

/-!
# Branches at infinity and finiteness of torus zero sets

An infinite common zero set of Laurent polynomials in finitely many variables has a coordinate
taking infinitely many values. In the coordinate ring this coordinate is transcendental, so
over an algebraically closed field there is a branch along which it has a pole. The leading
coefficients along the branch give a common torus zero of the initial forms for a nonzero
weight. This proves finiteness under Bernstein's non-degeneracy condition, even for systems
with fewer equations than variables, and so the number of zeros counted with multiplicity is finite.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, arXiv:1806.05346v1, Lemmas 2.16 and 2.20 and Corollary 3.13.
-/

public section

namespace TauCeti.LaurentRing

variable {k K ι : Type*} [Field k] [IsAlgClosed k] [Finite K]
  {f : ι → LaurentRing k K}

/-- If a Laurent system in finitely many variables over an algebraically closed field has
infinitely many common torus zeros, some branch annihilates the system and has nonzero weight. -/
theorem exists_branchWeight_ne_zero_of_infinite
    (hf : {x : K → kˣ | ∀ j, aeval x (f j) = 0}.Infinite) :
    ∃ φ : LaurentRing k K →ₐ[k] LaurentSeries k, (∀ j, φ (f j) = 0) ∧ branchWeight φ ≠ 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt Set.forall_finite_image_eval_iff.mp hf)
  let I := Ideal.span (Set.range f)
  -- A polynomial relation on the i-th coordinate would have infinitely many roots.
  have hX : Transcendental k (Ideal.Quotient.mkₐ k I (X i)) := by
    refine transcendental_iff.mpr fun p hp ↦ p.eq_zero_of_infinite_isRoot ?_
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem] at hp
    refine (Set.Infinite.image Units.val_injective.injOn hi).mono ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h := mem_torusIdeal.mp ((span_range_le_torusIdeal_iff.mpr hx) hp)
    rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.coe_aeval_eq_eval] at h
    exact Polynomial.IsRoot.def.mpr h
  obtain ⟨ψ, hψ⟩ := transcendental_iff_exists_algHom_order_neg.mp hX
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ k I), fun j ↦ ?_, fun h ↦ ?_⟩
  · rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), map_zero]
  · exact hψ.ne (by simpa using congrFun h i)

/-- A BKK non-degenerate system in finitely many variables over an algebraically closed field
has only finitely many common zeros on the torus. -/
theorem IsBKKNondegenerate.finite_setOf_aeval_eq_zero (hf : IsBKKNondegenerate f) :
    {x : K → kˣ | ∀ j, aeval x (f j) = 0}.Finite := by
  by_contra h
  obtain ⟨φ, hφ, hν⟩ := exists_branchWeight_ne_zero_of_infinite h
  obtain ⟨j, hj⟩ := isBKKNondegenerate_iff.mp hf _ hν (branchLeadingCoeff φ)
  exact hj (aeval_initialForm_eq_zero_of_apply_eq_zero φ (hφ j))

/-- A BKK non-degenerate system in finitely many variables over an algebraically closed field has
finitely many common zeros on the torus, counted with multiplicity. -/
theorem IsBKKNondegenerate.torusRootCount_ne_top (hf : IsBKKNondegenerate f) :
    torusRootCount f ≠ ⊤ :=
  torusRootCount_ne_top_of_finite hf.finite_setOf_aeval_eq_zero

end TauCeti.LaurentRing
