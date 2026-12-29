/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The discriminant of an orthogonal polynomial

For an orthogonality measure `μ` and an orthogonal system `p`, the member `p n` has leading
coefficient `k_n ≠ 0` and the `n` distinct real zeros `x_0 < ⋯ < x_{n-1}` given by
`TauCeti.OrthogonalPolynomials.zeros μ n`, so its discriminant is

`disc(p_n) = k_n ^ (2n - 2) ∏_{i < j} (x_i - x_j)²`,

and it is positive (DLMF 18.2.20; Ismail, §3.4, p. 67). For `n = 0, 1` both sides are `1`, the
value of Mathlib's `Polynomial.discr` on polynomials of degree at most `1`.

## Main results

* `TauCeti.OrthogonalPolynomials.IsOrthogonal.discr_eq`: the discriminant of `p n` in terms of
  its leading coefficient and its zeros.
* `TauCeti.OrthogonalPolynomials.IsOrthogonal.discr_pos`: the discriminant of `p n` is positive.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, §3.4, p. 67.
* *NIST Digital Library of Mathematical Functions*, 18.2.20.
-/

public section

open MeasureTheory Polynomial Finset

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]}

/-- **The discriminant of an orthogonal polynomial.** For an orthogonal system `p` of an
orthogonality measure `μ`, with `k_n` the leading coefficient of `p n` and `x_i = zeros μ n i` its
zeros, `disc(p_n) = k_n ^ (2n - 2) ∏_{i < j} (x_i - x_j)²`. -/
theorem IsOrthogonal.discr_eq (hp : IsOrthogonal μ p) (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    (p n).discr = (p n).leadingCoeff ^ (2 * n - 2) *
      ∏ i, ∏ j ∈ Ioi i, (zeros μ n i - zeros μ n j) ^ 2 := by
  have hpn := hp.eq_C_leadingCoeff_mul_monic hμ.integrable_pow (hμ.natCast_le_encard_support n)
  conv_lhs => rw [hpn, discr_C_mul _ (leadingCoeff_ne_zero.2 (hp.ne_zero n)), natDegree_monic,
    hμ.monic_eq_prod_zeros, discr_prod_X_sub_C]

/-- **The discriminant of an orthogonal polynomial is positive** (DLMF 18.2.20). For an
orthogonal system `p` of an orthogonality measure `μ`, `0 < disc(p_n)` for every `n`. -/
theorem IsOrthogonal.discr_pos (hp : IsOrthogonal μ p) (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    0 < (p n).discr := by
  rw [hp.discr_eq hμ n, show 2 * n - 2 = 2 * (n - 1) by omega, pow_mul]
  refine mul_pos (pow_pos (sq_pos_of_ne_zero ?_) _) (prod_pos fun i _ ↦ prod_pos fun j hj ↦ ?_)
  · exact leadingCoeff_ne_zero.2 (hp.ne_zero n)
  · exact sq_pos_of_ne_zero (sub_ne_zero.2 (hμ.zeros_strictMono n (mem_Ioi.1 hj)).ne)

end TauCeti.OrthogonalPolynomials
