/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bigraded.Stabilization

/-!
# Inverting the bidegrees of bigraded Poincaré series

Knot Floer homology and grid homology of the mirror image of a knot `K` are dual to those of `K`:
`HFK_m(m(K), a) ≅ HFK_(-m)(K, -a)`. The bidegree `(Maslov, Alexander)` is acted on by the negation
`(m, a) ↦ (-m, -a)` of `ℤ × ℤ`. This file records its action on bigraded Poincaré series
`TauCeti.Bigraded.Series`, the analogue of Mathlib's `LaurentPolynomial.invert`, so that the
duality can be stated as an equality of series.

Negation is additive, so its action on series is an algebra automorphism: it is compatible with
tensor products. It sends the stabilization factor `W`, with generators in bidegrees `(0, 0)` and
`(-1, -1)`, to `W` shifted by `(1, 1)`, and it turns the Alexander-graded Euler characteristic
`t ↦ χ(t)` into `t ↦ χ(t⁻¹)`, because `-m` and `m` have the same parity.

## Main definitions

* `TauCeti.Bigraded.invert`: the action of `(m, a) ↦ (-m, -a)` on bigraded Poincaré series.

## Main results

* `TauCeti.Bigraded.coeff_invert`: the coefficient of the inverted series in bidegree `g` is the
  coefficient of the original series in bidegree `-g`.
* `TauCeti.Bigraded.invert_W`: inverting `W` shifts it by `(1, 1)`.
* `TauCeti.Bigraded.euler_invert`: inversion inverts the Alexander variable of the Euler
  characteristic.

## References

* P. Ozsváth, Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. 186 (2004),
  Proposition 3.7, for the mirror duality of knot Floer homology.
* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 7.1, for its grid form.
-/

public section

namespace TauCeti

namespace Bigraded

open AddMonoidAlgebra

/-- The inverse of a bigraded Poincaré series: the series of the bigraded vector space whose piece
in bidegree `(-m, -a)` is the piece of the original space in bidegree `(m, a)`. It is an algebra
automorphism, so it is compatible with tensor products. -/
noncomputable def invert : Series ≃ₐ[ℕ] Series :=
  domCongr ℕ ℕ (AddEquiv.neg (ℤ × ℤ))

/-- The coefficient of the inverted series in bidegree `g` is the coefficient of the original
series in bidegree `-g`. -/
@[simp]
theorem coeff_invert (P : Series) (g : ℤ × ℤ) : (invert P).coeff g = P.coeff (-g) := by
  rw [invert, coeff_domCongr, AddEquiv.neg_symm, AddEquiv.neg_apply]

/-- Inversion moves a series concentrated in one bidegree to the opposite bidegree. -/
@[simp]
theorem invert_single (g : ℤ × ℤ) (r : ℕ) : invert (single g r) = single (-g) r :=
  domCongr_single _ _ _

/-- Inversion of series is its own inverse. -/
@[simp]
theorem invert_symm : invert.symm = invert := by
  rw [invert, domCongr_symm, AddEquiv.neg_symm]

/-- Inversion of series is an involution. -/
@[simp]
theorem invert_invert (P : Series) : invert (invert P) = P := by
  conv_lhs => rw [← invert_symm]
  exact invert.symm_apply_apply P

/-- Inversion preserves the total dimension. -/
@[simp]
theorem totalDim_invert (P : Series) : totalDim (invert P) = totalDim P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | single g r => rw [invert_single, totalDim_single, totalDim_single]

/-- Inverting the stabilization factor `W` shifts it by `(1, 1)`: its generators in bidegrees
`(0, 0)` and `(-1, -1)` go to bidegrees `(0, 0)` and `(1, 1)`. -/
theorem invert_W : invert W = single (1, 1) 1 * W := by
  have hW (g : ℤ × ℤ) : W.coeff g = (single (0 : ℤ × ℤ) 1 : Series).coeff g +
      (single (0 : ℤ × ℤ) 1 : Series).coeff (g + (1, 1)) := by
    simpa [one_def] using coeff_mul_W 1 g
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  obtain ⟨m, a⟩ := g
  rw [coeff_invert, coeff_mul_W, hW]
  simp only [coeff_single, Finsupp.single_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg]
  split_ifs <;> omega

/-- Inverting `W ^ k` shifts it by `(k, k)`. -/
theorem invert_W_pow (k : ℕ) : invert (W ^ k) = single ((k : ℤ), (k : ℤ)) 1 * W ^ k := by
  rw [map_pow, invert_W, mul_pow, single_pow, one_pow]
  congr 2
  ext <;> simp

/-- Inversion inverts the Alexander variable of the Euler characteristic: a class of bidegree
`(m, a)` contributes `(-1)^m T^a`, and its inverse `(-1)^(-m) T^(-a) = (-1)^m T^(-a)`. -/
@[simp]
theorem euler_invert (P : Series) : euler (invert P) = LaurentPolynomial.invert (euler P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | single g r =>
    obtain ⟨m, a⟩ := g
    have hinv : LaurentPolynomial.invert (single a ((m.negOnePow : ℤˣ) : ℤ)) =
        single (-a) ((m.negOnePow : ℤˣ) : ℤ) :=
      domCongr_single _ _ _
    rw [invert_single, Prod.neg_mk, euler_single, euler_single, map_mul, map_natCast, hinv,
      Int.negOnePow_neg]

end Bigraded

end TauCeti
