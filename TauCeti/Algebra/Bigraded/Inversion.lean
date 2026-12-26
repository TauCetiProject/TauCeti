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
in bidegree `(-m, -a)` is the piece of the original space in bidegree `(m, a)`, that is, the
reindexing `TauCeti.Bigraded.reindex` along the negation. It is an algebra automorphism, so it is
compatible with tensor products. -/
noncomputable def invert : Series ≃ₐ[ℕ] Series :=
  reindex (AddEquiv.neg (ℤ × ℤ))

/-- The coefficient of the inverted series in bidegree `g` is the coefficient of the original
series in bidegree `-g`. -/
@[simp]
theorem coeff_invert (P : Series) (g : ℤ × ℤ) : (invert P).coeff g = P.coeff (-g) := by
  rw [invert, coeff_reindex, AddEquiv.neg_symm, AddEquiv.neg_apply]

/-- Inversion moves a series concentrated in one bidegree to the opposite bidegree. -/
@[simp]
theorem invert_single (g : ℤ × ℤ) (r : ℕ) : invert (single g r) = single (-g) r :=
  reindex_single _ _ _

/-- Inversion of series is its own inverse. -/
@[simp]
theorem invert_symm : invert.symm = invert := by
  rw [invert, reindex_symm, AddEquiv.neg_symm]

/-- Inversion of series is an involution. -/
@[simp]
theorem invert_invert (P : Series) : invert (invert P) = P := by
  simpa only [invert_symm] using invert.symm_apply_apply P

/-- Inversion preserves the total dimension. -/
@[simp]
theorem totalDim_invert (P : Series) : totalDim (invert P) = totalDim P :=
  totalDim_reindex _ P

/-- Inverting the stabilization factor `W` shifts it by `(1, 1)`: its generators in bidegrees
`(0, 0)` and `(-1, -1)` go to bidegrees `(0, 0)` and `(1, 1)`. -/
theorem invert_W : invert W = single (1, 1) 1 * W :=
  reindex_W (Prod.ext (by simp) (by simp))

/-- Inverting `W ^ k` shifts it by `(k, k)`. -/
theorem invert_W_pow (k : ℕ) : invert (W ^ k) = single ((k : ℤ), (k : ℤ)) 1 * W ^ k :=
  reindex_W_pow (Prod.ext (by simp) (by simp)) k

/-- Inversion inverts the Alexander variable of the Euler characteristic: a class of bidegree
`(m, a)` contributes `(-1)^m T^a`, and its inverse `(-1)^(-m) T^(-a) = (-1)^m T^(-a)`. -/
@[simp]
theorem euler_invert (P : Series) : euler (invert P) = LaurentPolynomial.invert (euler P) :=
  euler_reindex _ (fun g => by rw [AddEquiv.neg_apply, Prod.fst_neg, Int.negOnePow_neg])
    (fun g => by rw [AddEquiv.neg_apply, Prod.snd_neg]) P

end Bigraded

end TauCeti
