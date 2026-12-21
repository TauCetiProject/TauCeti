/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.NonUnitalSubring.Defs
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Laurent polynomials with only negative exponents

The Laurent polynomials all of whose exponents are negative form a non-unital subring
`LaurentPolynomial.negativePart R`, that is `T⁻¹ R[T⁻¹]`, of `R[T;T⁻¹]`.

If `R` has no additive torsion, then every antisymmetric Laurent polynomial `s`, that is
`invert s = -s`, can be written as `p - invert p` for a unique `p` in the negative part
(`LaurentPolynomial.existsUnique_mem_negativePart_sub_invert_eq`). This is the arithmetic input in
the construction of bases fixed by a bar involution (`Module.Basis.barInvariant`).

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Section 24.2.
-/

public section

open Polynomial

namespace LaurentPolynomial

section Ring

variable {R : Type*} [Ring R]

variable (R) in
/-- The Laurent polynomials all of whose exponents are negative. -/
def negativePart : NonUnitalSubring R[T;T⁻¹] where
  carrier := {p | ∀ n : ℤ, 0 ≤ n → p.coeff n = 0}
  zero_mem' := fun n _ ↦ by simp
  add_mem' := fun hp hq n hn ↦ by simp [hp n hn, hq n hn]
  neg_mem' := fun hp n hn ↦ by simp [hp n hn]
  mul_mem' := fun {p q} hp hq n hn ↦ by
    classical
    by_contra h
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.1
      (AddMonoidAlgebra.support_coeff_mul_subset p q (Finsupp.mem_support_iff.2 h))
    have hi' : i < 0 := by
      by_contra hi'
      exact Finsupp.mem_support_iff.1 hi (hp i (not_lt.1 hi'))
    have hj' : j < 0 := by
      by_contra hj'
      exact Finsupp.mem_support_iff.1 hj (hq j (not_lt.1 hj'))
    omega

/-- A Laurent polynomial is in the negative part if its coefficients at nonnegative exponents
vanish. -/
theorem mem_negativePart {p : R[T;T⁻¹]} :
    p ∈ negativePart R ↔ ∀ n : ℤ, 0 ≤ n → p.coeff n = 0 := Iff.rfl

end Ring

variable {R : Type*} [CommRing R]

/-- A Laurent polynomial in the negative part that is fixed by inversion is zero. -/
theorem eq_zero_of_mem_negativePart_of_invert_eq {p : R[T;T⁻¹]} (hp : p ∈ negativePart R)
    (h : invert p = p) : p = 0 := by
  ext n
  rcases le_total 0 n with hn | hn
  · simpa using hp n hn
  · rw [← h, invert_apply]
    simpa using hp (-n) (by omega)

/-- An antisymmetric Laurent polynomial over a ring without additive torsion is `p - invert p` for a
unique `p` with only negative exponents. -/
theorem existsUnique_mem_negativePart_sub_invert_eq [IsAddTorsionFree R] {s : R[T;T⁻¹]}
    (hs : invert s = -s) : ∃! p, p ∈ negativePart R ∧ p - invert p = s := by
  have h0 : s.coeff 0 = 0 := by
    have h : s.coeff 0 = -s.coeff 0 := by
      simpa using congrArg (fun p : R[T;T⁻¹] ↦ p.coeff 0) hs
    exact self_eq_neg.1 h
  have hmem : -invert (trunc s).toLaurent ∈ negativePart R := fun n hn ↦ by
    have h : (trunc s).toLaurent.coeff (-n) = 0 := by
      rcases hn.eq_or_lt with rfl | hn
      · simpa [h0] using coeff_toLaurent_natCast (trunc s) 0
      · exact coeff_toLaurent_eq_zero_of_neg _ (by omega)
    rw [AddMonoidAlgebra.coeff_neg, neg_apply, invert_apply, h, neg_zero]
  have hsub : -invert (trunc s).toLaurent - invert (-invert (trunc s).toLaurent) = s := by
    rw [map_neg, involutive_invert, neg_sub_neg]
    exact toLaurent_trunc_sub_invert_of_invert_eq_neg hs h0
  refine ⟨_, ⟨hmem, hsub⟩, fun q hq ↦ sub_eq_zero.1 ?_⟩
  refine eq_zero_of_mem_negativePart_of_invert_eq (sub_mem hq.1 hmem) ?_
  rw [map_sub]
  linear_combination hsub - hq.2

end LaurentPolynomial
