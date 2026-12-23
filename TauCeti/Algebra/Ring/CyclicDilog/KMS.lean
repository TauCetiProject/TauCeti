/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CyclicDilog.Basic
public import TauCeti.Algebra.Ring.QPochhammer.CyclicHypergeom
import Mathlib.Tactic.LinearCombination

/-!
# The Kashaev–Mangazeev–Stroganov identity with denominators cleared

Let `ζ` be a primitive `n`-th root of unity in a field, `D_ζ` the cyclic dilogarithm
`TauCeti.cyclicDilog` and `f` the cyclic hypergeometric sum `TauCeti.cyclicHypergeom`. The identity
of Kashaev, Mangazeev and Stroganov is

`f(x, y | z) ^ n * D_ζ(x⁻¹) * D_ζ(ζ y) * D_ζ(ζ / z) =
  (ζ y) ^ (n (n - 1) / 2) * D_ζ(1) * D_ζ(ζ y / x) * D_ζ(x / (y z))`

at the points of the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n` with `x, y, z ≠ 0` and
`x ^ n ≠ 1`. This file does not prove it. It shows that at all points with `x, y, z ≠ 0` and
`x ^ n ≠ 1`, on the hypersurface or not, and for every `n`-th root of unity `ζ`, the identity is
equivalent to the equation

`N(x, y, z) ^ n * H(x, 1) * D_ζ(ζ y) * H(z, ζ) =
  ζ ^ (n (n - 1) / 2) * (1 - x ^ n) ^ n * D_ζ(1) * H(x, ζ y) * H(y z, x)`

between polynomials in `ζ, x, y, z` with integer coefficients. Here
`N = TauCeti.cyclicHypergeomNumerator` and `H(u, v) = TauCeti.cyclicDilogHomogenized n ζ u v` is the
homogeneous form of `D_ζ(v / u)`. The polynomial equation makes sense in every commutative ring and
is compatible with ring homomorphisms, so it can be transported between fields of different
characteristics.

## Main results

* `TauCeti.kms_iff_cleared`: the identity is equivalent to its form with denominators cleared.

## References

* R. M. Kashaev, V. V. Mangazeev and Yu. G. Stroganov, *Star-square and tetrahedron equations in
  the Baxter–Bazhanov model*, Internat. J. Modern Phys. A 8 (1993), 1399–1409.
* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238, Appendix A, Proposition 8.1.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] {n : ℕ} {ζ x y z : K}

/-- **Clearing denominators in the Kashaev–Mangazeev–Stroganov identity.** For an `n`-th root of
unity `ζ` and nonzero `x, y, z` with `x ^ n ≠ 1`, the identity is equivalent to an equation between
polynomials in `ζ, x, y, z` with integer coefficients. -/
theorem kms_iff_cleared (hζ : ζ ^ n = 1) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxn : x ^ n ≠ 1) :
    cyclicHypergeom n ζ x y z ^ n * cyclicDilog n ζ x⁻¹ * cyclicDilog n ζ (ζ * y) *
          cyclicDilog n ζ (ζ / z) =
        (ζ * y) ^ (n * (n - 1) / 2) * cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y / x) *
          cyclicDilog n ζ (x / (y * z)) ↔
      cyclicHypergeomNumerator n ζ x y z ^ n * cyclicDilogHomogenized n ζ x 1 *
          cyclicDilog n ζ (ζ * y) * cyclicDilogHomogenized n ζ z ζ =
        ζ ^ (n * (n - 1) / 2) * (1 - x ^ n) ^ n * cyclicDilog n ζ 1 *
          cyclicDilogHomogenized n ζ x (ζ * y) * cyclicDilogHomogenized n ζ (y * z) x := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hxn (by rw [h, pow_zero])
  have hζxn : (ζ * x) ^ n = x ^ n := by rw [mul_pow, hζ, one_mul]
  have hq := qPochhammer_ne_zero_of_pow_ne_one hζ (hζxn ▸ hxn)
  -- Both sides of the cleared equation carry the common factor `c`.
  have hc : qPochhammer (ζ * x) ζ n ^ n * x ^ (n * (n - 1) / 2) * z ^ (n * (n - 1) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hq n)) (pow_ne_zero _ hx)) (pow_ne_zero _ hz)
  -- The two full denominators agree for primitive `ζ`; otherwise `D_ζ(1) = 0`.
  have hD : (1 - x ^ n) ^ n * cyclicDilog n ζ 1 =
      qPochhammer (ζ * x) ζ n ^ n * cyclicDilog n ζ 1 := by
    by_cases hp : IsPrimitiveRoot ζ n
    · rw [hp.qPochhammer_eq_one_sub_pow hn, hζxn]
    · rw [cyclicDilog_one_eq_zero hζ hn hp, mul_zero, mul_zero]
  rw [mul_assoc (ζ ^ _) ((1 - x ^ n) ^ n), hD,
    cyclicHypergeomNumerator_eq_mul_cyclicHypergeom fun k _ ↦ hq k,
    cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ hx,
    cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ hx,
    cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ hz,
    cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ (mul_ne_zero hy hz), one_div,
    ← mul_right_inj' hc]
  simp only [mul_pow]
  constructor <;> intro h <;> linear_combination h

end TauCeti
