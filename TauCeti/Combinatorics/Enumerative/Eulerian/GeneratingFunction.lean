/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.RingTheory.Polynomial.Eulerian
import TauCeti.RingTheory.PowerSeries.Eulerian
import TauCeti.RingTheory.PowerSeries.Exp.Basic

/-!
# The exponential generating function of the Eulerian polynomials

Let `A` be a commutative `ℚ`-algebra and let `Aₙ(X) = TauCeti.eulerianPolynomial n`, the polynomial
whose coefficient of `Xᵏ` is the number of permutations of `n` letters with `k` descents
(`TauCeti.coeff_eulerianPolynomial`). In `A[X]⟦t⟧`,

`∑ₙ Aₙ(X) tⁿ / n! = (X - 1) / (X - exp ((X - 1) t))`.

The identity is stated with the denominator cleared. The constant coefficient `X - 1` of the
denominator is not a zero divisor of `A[X]`, so the identity determines the series.

It is derived from the same statement for the shifted Eulerian polynomials
`P_n(X; c) = TauCeti.shiftedEulerianPolynomial c n`, of which `Aₙ(X) = P_n(X; 1)` is a special case:

`∑ₙ P_n(X; c) tⁿ / n! = (1 - X) exp (c (1 - X) t) / (1 - X exp ((1 - X) t))`.

## Main results

* `TauCeti.egf_shiftedEulerianPolynomial_add`: adding `d` to the shift `c` multiplies the
  exponential generating function by `exp (d (1 - X) t)`.
* `TauCeti.egf_shiftedEulerianPolynomial_mul_one_sub_C_X_mul_rescale_exp`: the
  generating function of the `P_n(X; c)`.
* `TauCeti.egf_eulerianPolynomial_mul_C_X_sub_rescale_exp`: the generating function of
  the Eulerian polynomials.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, §1.4, Proposition 1.4.5, equation (1.40). Stanley's polynomial is `X Aₙ(X)` for `n ≥ 1`.
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0),
  `EnumerativeCombinatorics/Permutation/EulerianNumber.lean`, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa: `egf_eulerianPoly_mul`, which is Stanley's form over
  `ℚ`. The proof here follows the same plan, for the shifted polynomials.
-/

public section

namespace TauCeti

open Polynomial
open PowerSeries (rescale exp)

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Adding `d` to the shift multiplies the exponential generating function of the shifted Eulerian
polynomials by `exp (d (1 - X) t)`. -/
theorem egf_shiftedEulerianPolynomial_add (c d : A) :
    egf (shiftedEulerianPolynomial (c + d)) =
      egf (shiftedEulerianPolynomial c) * rescale (C d * (1 - X)) (exp A[X]) := by
  rw [rescale_exp_eq_egf, egf_mul_egf, egf_inj]
  ext1 n
  rw [hurwitzMul_def, shiftedEulerianPolynomial_add_left]

/-- **The exponential generating function of the shifted Eulerian polynomials**:
`∑ₙ P_n(X; c) tⁿ / n! = (1 - X) exp (c (1 - X) t) / (1 - X exp ((1 - X) t))` in `A[X]⟦t⟧`, with the
denominator cleared. -/
theorem egf_shiftedEulerianPolynomial_mul_one_sub_C_X_mul_rescale_exp (c : A) :
    egf (shiftedEulerianPolynomial c) *
        (1 - PowerSeries.C X * rescale (1 - X) (exp A[X])) =
      PowerSeries.C (1 - X) * rescale (C c * (1 - X)) (exp A[X]) := by
  have hadd := egf_shiftedEulerianPolynomial_add c 1
  rw [C_1, one_mul] at hadd
  have hX : PowerSeries.C X * egf (shiftedEulerianPolynomial (c + 1)) =
      egf (shiftedEulerianPolynomial c) -
        PowerSeries.C (1 - X) * rescale (C c * (1 - X)) (exp A[X]) := by
    ext1 n
    simp only [rescale_exp_eq_egf, LinearMap.map_sub, PowerSeries.coeff_C_mul, coeff_egf,
      mul_pow, ← C_pow]
    linear_combination algebraMap ℚ A[X] (1 / n.factorial) *
      X_mul_shiftedEulerianPolynomial_add_one_left c n
  rw [hadd] at hX
  linear_combination -hX

variable (A) in
/-- **The exponential generating function of the Eulerian polynomials**:
`∑ₙ Aₙ(X) tⁿ / n! = (X - 1) / (X - exp ((X - 1) t))` in `A[X]⟦t⟧`, with the denominator cleared, for
every commutative `ℚ`-algebra `A`. -/
theorem egf_eulerianPolynomial_mul_C_X_sub_rescale_exp :
    egf (fun n => (eulerianPolynomial n).map (Int.castRingHom A)) *
        (PowerSeries.C X - rescale (X - 1) (exp A[X])) =
      PowerSeries.C (X - 1) := by
  have h := egf_shiftedEulerianPolynomial_mul_one_sub_C_X_mul_rescale_exp (1 : A)
  have hexp := PowerSeries.rescale_exp_mul_rescale_neg_exp (1 - X : A[X])
  rw [C_1, one_mul] at h
  simp only [← shiftedEulerianPolynomial_one_left]
  rw [← neg_sub 1 X, map_neg]
  linear_combination -rescale (-(1 - X)) (exp A[X]) * h -
    (egf (shiftedEulerianPolynomial (1 : A)) * PowerSeries.C X + PowerSeries.C (1 - X)) * hexp

end TauCeti
