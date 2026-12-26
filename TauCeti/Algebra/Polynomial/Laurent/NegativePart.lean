/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.NonUnitalSubring.Defs
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MonoidAlgebra.Supported
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Laurent polynomials with only negative exponents

The Laurent polynomials all of whose exponents are negative form a non-unital subring
`TauCeti.negativePart R`, that is `T⁻¹ R[T⁻¹]`, of `R[T;T⁻¹]`.

Every antisymmetric Laurent polynomial `s`, that is `invert s = -s`, with constant coefficient `0`
can be written as `p - invert p` for a unique `p` in the negative part
(`TauCeti.existsUnique_mem_negativePart_sub_invert_eq_of_coeff_zero`). If `2` is regular in `R`,
then the constant coefficient of an antisymmetric Laurent polynomial is always `0`
(`TauCeti.existsUnique_mem_negativePart_sub_invert_eq`). This is the arithmetic input in the
construction of the Kazhdan–Lusztig basis, and of bases fixed by a bar involution
(`Module.Basis.barInvariant`).

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Section 24.2.
-/

public section

open LaurentPolynomial Polynomial

namespace TauCeti

section Ring

variable {R : Type*} [Ring R]

variable (R) in
/-- The Laurent polynomials all of whose exponents are negative. -/
noncomputable def negativePart : NonUnitalSubring R[T;T⁻¹] where
  __ := (AddMonoidAlgebra.supported R R (Set.Iio (0 : ℤ))).toAddSubgroup
  mul_mem' hp hq := AddMonoidAlgebra.mul_mem_supported_of_add_subset
    (Set.add_subset_iff.2 fun _ hi _ hj ↦ Set.mem_Iio.2 (add_neg hi hj)) hp hq

/-- A Laurent polynomial is in the negative part if its coefficients at nonnegative exponents
vanish. -/
theorem mem_negativePart {p : R[T;T⁻¹]} :
    p ∈ negativePart R ↔ ∀ n : ℤ, 0 ≤ n → p.coeff n = 0 :=
  AddMonoidAlgebra.mem_supported'.trans <| forall_congr' fun n ↦ by rw [Set.mem_Iio, not_lt]

end Ring

variable {R : Type*} [CommRing R]

/-- A Laurent polynomial in the negative part that is fixed by inversion is zero. -/
theorem eq_zero_of_mem_negativePart_of_invert_eq {p : R[T;T⁻¹]} (hp : p ∈ negativePart R)
    (h : invert p = p) : p = 0 := by
  rw [mem_negativePart] at hp
  ext n
  rcases le_total 0 n with hn | hn
  · simpa using hp n hn
  · rw [← h, invert_apply]
    simpa using hp (-n) (by omega)

/-- If the constant coefficient of `s` is zero, then the negated inversion of the polynomial part of
`s` has only negative exponents. -/
theorem neg_invert_toLaurent_trunc_mem_negativePart {s : R[T;T⁻¹]} (h0 : s.coeff 0 = 0) :
    -invert (trunc s).toLaurent ∈ negativePart R := mem_negativePart.2 fun n hn ↦ by
  have h : (trunc s).toLaurent.coeff (-n) = 0 := by
    rcases hn.eq_or_lt with rfl | hn
    · simpa [h0] using coeff_toLaurent_natCast (trunc s) 0
    · exact coeff_toLaurent_eq_zero_of_neg _ (by omega)
  rw [AddMonoidAlgebra.coeff_neg, neg_apply, invert_apply, h, neg_zero]

/-- An antisymmetric Laurent polynomial with constant coefficient zero is `p - invert p` for the
negated inversion `p` of its polynomial part. -/
private theorem neg_invert_toLaurent_trunc_sub_invert {s : R[T;T⁻¹]} (hs : invert s = -s)
    (h0 : s.coeff 0 = 0) :
    -invert (trunc s).toLaurent - invert (-invert (trunc s).toLaurent) = s := by
  rw [map_neg, involutive_invert, neg_sub_neg]
  exact toLaurent_trunc_sub_invert_of_invert_eq_neg hs h0

/-- An antisymmetric Laurent polynomial with constant coefficient zero is `p - invert p` for a
unique `p` with only negative exponents. -/
theorem existsUnique_mem_negativePart_sub_invert_eq_of_coeff_zero {s : R[T;T⁻¹]}
    (hs : invert s = -s) (h0 : s.coeff 0 = 0) : ∃! p, p ∈ negativePart R ∧ p - invert p = s := by
  have hmem := neg_invert_toLaurent_trunc_mem_negativePart h0
  have hsub := neg_invert_toLaurent_trunc_sub_invert hs h0
  refine ⟨_, ⟨hmem, hsub⟩, fun q hq ↦ sub_eq_zero.1 ?_⟩
  refine eq_zero_of_mem_negativePart_of_invert_eq (sub_mem hq.1 hmem) ?_
  rw [map_sub]
  linear_combination hsub - hq.2

/-- If `2` is regular in `R`, then an antisymmetric Laurent polynomial over `R` is `p - invert p`
for a unique `p` with only negative exponents. -/
theorem existsUnique_mem_negativePart_sub_invert_eq (h2 : IsRegular (2 : R)) {s : R[T;T⁻¹]}
    (hs : invert s = -s) : ∃! p, p ∈ negativePart R ∧ p - invert p = s := by
  refine existsUnique_mem_negativePart_sub_invert_eq_of_coeff_zero hs (h2.left ?_)
  have h : s.coeff 0 = -s.coeff 0 := by
    simpa using congrArg (fun p : R[T;T⁻¹] ↦ p.coeff 0) hs
  linear_combination h

end TauCeti
