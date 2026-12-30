/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewPolynomial.Basic
import TauCeti.Algebra.OreExtension.Division
import TauCeti.Algebra.OreExtension.SkewPolynomial

/-!
# Right division with remainder for skew polynomials

Let `R` be a ring with an action of `Multiplicative ℕ`, so that `X * a = φ a * X` in Mathlib's
`SkewPolynomial R`, for `φ` the action of the generator. If the leading coefficient of `g` is a
unit, every skew polynomial is `q * g + r` for unique `q` and `r` with `r` of smaller degree than
`g`. This is division in the Ore extension `R[X; φ, 0]`, read through
`TauCeti.OreExtension.skewPolynomialEquiv`.

Mathlib has no degree for skew polynomials, so both degree bounds are stated as the vanishing of
coefficients: `g` has degree at most `n` when `g.coeff i = 0` for `i > n`, and `r` has degree less
than `n` when `r.coeff i = 0` for `i ≥ n`. The bound on `r` is stated in the same way in
`TauCeti.OreExtension.exists_eq_mul_left_add_of_isUnit_coeff`, whose bound on `g` is
`g.natDegree ≤ n`.

## Main statements

* `SkewPolynomial.existsUnique_eq_mul_left_add_of_isUnit_coeff`: right division with remainder.

## References

* O. Ore, *Theory of non-commutative polynomials*, Ann. of Math. 34 (1933), 480–508.
-/

public section

open Multiplicative TauCeti.OreExtension

namespace SkewPolynomial

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R] {g : SkewPolynomial R}
  {n : ℕ}

/-- **Right division by a skew polynomial with unit leading coefficient.** If `g` has degree at
most `n` and a unit coefficient in degree `n`, then every skew polynomial is `q * g + r` for unique
`q` and `r` with `r` vanishing in degrees `n` and above. -/
theorem existsUnique_eq_mul_left_add_of_isUnit_coeff (hg : ∀ i, n < i → g.coeff i = 0)
    (hgn : IsUnit (g.coeff n)) (f : SkewPolynomial R) :
    ∃! qr : SkewPolynomial R × SkewPolynomial R,
      f = qr.1 * g + qr.2 ∧ ∀ i, n ≤ i → qr.2.coeff i = 0 := by
  -- Transport `f` and `g` to the Ore extension by the inverse of the isomorphism `e`.
  let e := skewPolynomialEquiv
    (σ := (MulSemiringAction.toRingHom (Multiplicative ℕ) R (ofAdd 1)).toIntAlgHom) (R := R)
    fun _ ↦ by rw [RingHom.toIntAlgHom_apply, MulSemiringAction.toRingHom_apply]
  have hg' : (e.symm g).natDegree ≤ n :=
    natDegree_le_iff.2 fun i hi ↦ by rw [coeff_skewPolynomialEquiv_symm, hg i hi]
  have hgn' : IsUnit ((e.symm g).coeff n) := by rwa [coeff_skewPolynomialEquiv_symm]
  obtain ⟨q, r, hf, hr⟩ := exists_eq_mul_left_add_of_isUnit_coeff hg' hgn' (e.symm f)
  refine ⟨(e q, e r), ⟨e.symm.injective (by simp [hf]), fun i hi ↦ ?_⟩, ?_⟩
  · rw [coeff_skewPolynomialEquiv, hr i hi]
  · rintro ⟨q', r'⟩ ⟨rfl, hr'⟩
    rw [map_add, map_mul, mul_left_add_eq_mul_left_add_iff_of_isUnit_coeff hg' hgn'
      (fun i hi ↦ by rw [coeff_skewPolynomialEquiv_symm, hr' i hi]) hr] at hf
    rw [← hf.1, ← hf.2, e.apply_symm_apply, e.apply_symm_apply]

end SkewPolynomial
