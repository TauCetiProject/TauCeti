/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Polynomial.Squarefree.GcdDerivative

/-!
# The squarefree part and the `p`-th power part over a perfect field

Let `K` be a perfect field of characteristic `p`, where `p = 0` is allowed, and let
`f = lc(f) ∏ g ^ e_g` be the factorization of a nonzero `f ∈ K[X]` into monic irreducible
factors. Put `u = gcd(f, f')` and `v = f / u`. Every irreducible polynomial over `K` is separable,
so the condition `e_g g' = 0` of the formulas over an arbitrary field
(`TauCeti.Algebra.Polynomial.Squarefree.GcdDerivative`) becomes `p ∣ e_g`: the multiplicity of `g`
in `u` is `e_g` if `p ∣ e_g` and `e_g - 1` otherwise, `v` is `lc(f)` times the product of the `g`
with `p ∤ e_g`, and `w = u / gcd(u, v ^ deg f)` is the product of the `g ^ e_g` with `p ∣ e_g`.

So `w` is the `p`-th power of `h = ∏ g ^ (e_g / p)`. For prime `p`, the monic irreducible factors
of `f` are those of the squarefree polynomial `v` and those of `h`
(`Polynomial.primeFactors_eq_union_gcd_derivative`), and `p * deg h = deg w ≤ deg f`
(`Polynomial.natDegree_gcd_derivative_div_gcd_pow_le`). This reduces the factorization of `f` to
that of squarefree polynomials, by recursion on the degree.

## Main results

* `Polynomial.count_normalizedFactors_gcd_derivative_of_perfectField`: the multiplicities in
  `gcd(f, f')`.
* `Polynomial.div_gcd_derivative_eq_C_mul_prod`: `f / gcd(f, f') = lc(f) ∏ g` over the `g` with
  `p ∤ e_g`.
* `Polynomial.gcd_derivative_div_gcd_pow_eq_prod`: `u / gcd(u, v ^ deg f) = ∏ g ^ e_g` over the
  `g` with `p ∣ e_g`.
* `Polynomial.gcd_derivative_div_gcd_pow_eq_pow`: this quotient is the `p`-th power of
  `∏ g ^ (e_g / p)`.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, Exercise 14.27, p. 426 (monic `f` over a finite field).
* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., Cambridge
  University Press, 2009, Theorem 20.4, p. 527, and Theorem 20.5, p. 528.
-/

public section

open UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] [PerfectField K] [DecidableEq K] (p : ℕ) [CharP K p]

omit [DecidableEq K] in
/-- For an irreducible `g` over a perfect field of characteristic `p`, the condition `n g' = 0`
says that `p ∣ n`. -/
private theorem natCast_eq_zero_or_derivative_eq_zero_iff {g : K[X]} (hg : Irreducible g)
    {n : ℕ} : (n : K) = 0 ∨ derivative g = 0 ↔ p ∣ n := by
  rw [CharP.cast_eq_zero_iff K p, or_iff_left ((separable_iff_derivative_ne_zero hg).mp
    (PerfectField.separable_of_irreducible hg))]

/-- Over a perfect field of characteristic `p`, a normalized factor of `f` of multiplicity `e` has
multiplicity `e` in `gcd(f, f')` if `p ∣ e`, and `e - 1` otherwise. No other normalized factors
occur, which is the case `e = 0`. -/
theorem count_normalizedFactors_gcd_derivative_of_perfectField (f g : K[X]) :
    (normalizedFactors (gcd f (derivative f))).count g =
      if p ∣ (normalizedFactors f).count g then (normalizedFactors f).count g
      else (normalizedFactors f).count g - 1 := by
  rw [count_normalizedFactors_gcd_derivative]
  by_cases hg : g ∈ normalizedFactors f
  · simp only [natCast_eq_zero_or_derivative_eq_zero_iff p (irreducible_of_normalized_factor g hg)]
  · simp [Multiset.count_eq_zero.mpr hg]

/-- **The squarefree part over a perfect field.** In characteristic `p` (`p = 0` allowed),
`f / gcd(f, f')` is `lc(f)` times the product of the monic irreducible factors of `f` whose
multiplicity is not divisible by `p`. Both sides are `0` for `f = 0`. -/
theorem div_gcd_derivative_eq_C_mul_prod (f : K[X]) :
    f / gcd f (derivative f) = C f.leadingCoeff *
      ∏ g ∈ primeFactors f with ¬p ∣ (normalizedFactors f).count g, g := by
  rw [div_gcd_derivative_eq_C_mul_prod_primeFactors]
  congr 1
  refine Finset.prod_congr (Finset.filter_congr fun g hg ↦ ?_) fun _ _ ↦ rfl
  rw [← not_or, natCast_eq_zero_or_derivative_eq_zero_iff p
    (irreducible_of_normalized_factor g (mem_primeFactors.mp hg))]

/-- **The `p`-th power part over a perfect field.** In characteristic `p` (`p = 0` allowed), put
`u = gcd(f, f')` and `v = f / u` for `f ≠ 0`. Then `u / gcd(u, v ^ deg f)` is the product of the
powers `g ^ e` of the monic irreducible factors `g` of `f` whose multiplicity `e` is divisible by
`p`. For `f = 0` the quotient is `0` and the product is `1`. -/
theorem gcd_derivative_div_gcd_pow_eq_prod {f : K[X]} (hf : f ≠ 0) :
    gcd f (derivative f) /
        gcd (gcd f (derivative f)) ((f / gcd f (derivative f)) ^ f.natDegree) =
      ∏ g ∈ primeFactors f with p ∣ (normalizedFactors f).count g,
        g ^ (normalizedFactors f).count g := by
  rw [gcd_derivative_div_gcd_pow_eq_prod_primeFactors hf]
  refine Finset.prod_congr (Finset.filter_congr fun g hg ↦ ?_) fun _ _ ↦ rfl
  exact natCast_eq_zero_or_derivative_eq_zero_iff p
    (irreducible_of_normalized_factor g (mem_primeFactors.mp hg))

/-- The `p`-th power part of `f ≠ 0` is the `p`-th power of the product of the `g ^ (e / p)` over
the monic irreducible factors `g` of `f` whose multiplicity `e` is divisible by `p`. For `p = 0`
there are none, and both sides are `1`. -/
theorem gcd_derivative_div_gcd_pow_eq_pow {f : K[X]} (hf : f ≠ 0) :
    gcd f (derivative f) /
        gcd (gcd f (derivative f)) ((f / gcd f (derivative f)) ^ f.natDegree) =
      (∏ g ∈ primeFactors f with p ∣ (normalizedFactors f).count g,
        g ^ ((normalizedFactors f).count g / p)) ^ p := by
  rw [gcd_derivative_div_gcd_pow_eq_prod p hf, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun g hg ↦ ?_
  rw [← pow_mul, Nat.div_mul_cancel (Finset.mem_filter.mp hg).2]

end Polynomial
