/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.FieldTheory.IsRealClosed.Basic
import TauCeti.Algebra.Polynomial.RealClosed.SumTwoSquares
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Nonnegative binary forms are sums of two squares

Let `R` be an ordered real closed field. A form of degree `2 * d` in two variables over `R` that is
nonnegative on `R²` is a sum of the squares of two forms of degree `d`
(`MvPolynomial.IsHomogeneous.exists_eq_sq_add_sq_of_nonneg`).
Setting the second variable to `1` gives a nonnegative polynomial in one variable of degree at most
`2 * d`. This is a sum of two squares of polynomials of at most half its degree
(`Polynomial.exists_eq_sq_add_sq_of_nonneg`), and Mathlib's `Polynomial.homogenize` returns the two
squares to forms of degree `d`. Together with the case of one variable, this is Hilbert's positive
case of nonnegative forms in two variables.

## Main results

* `MvPolynomial.IsHomogeneous.exists_eq_sq_add_sq_of_nonneg`: a nonnegative binary form of
  degree `2 * d` over an ordered real closed field is a sum of the squares of two binary forms of
  degree `d`.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 6.3.7,
  p. 114.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §3a.
-/

public section

namespace MvPolynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Nonnegative binary forms are sums of two squares.** A form `f` of degree `2 * d` in two
variables over an ordered real closed field `R` that is nonnegative on `R²` is `a ^ 2 + b ^ 2` for
forms `a` and `b` of degree `d` (Hilbert 1888 and Reznick 2000, §3a, over `ℝ`). -/
theorem IsHomogeneous.exists_eq_sq_add_sq_of_nonneg {f : MvPolynomial (Fin 2) R} {d : ℕ}
    (hf : f.IsHomogeneous (2 * d)) (hnn : ∀ x, 0 ≤ eval x f) :
    ∃ a b : MvPolynomial (Fin 2) R, a.IsHomogeneous d ∧ b.IsHomogeneous d ∧ f = a ^ 2 + b ^ 2 := by
  set p : Polynomial R := MvPolynomial.aeval ![Polynomial.X, 1] f with hp
  have hfp : p.homogenize (2 * d) = f := Polynomial.homogenize_eq_of_isHomogeneous hf hp.symm
  have hdeg : p.natDegree ≤ 2 * d := hf.natDegree_aeval_X_one_le
  have hpnn (t : R) : 0 ≤ p.eval t := by
    simpa [← hfp, Polynomial.eval_homogenize hdeg] using hnn ![t, 1]
  obtain ⟨a, b, hab, ha, hb⟩ := Polynomial.exists_eq_sq_add_sq_of_nonneg hpnn
  refine ⟨a.homogenize d, b.homogenize d, Polynomial.isHomogeneous_homogenize _,
    Polynomial.isHomogeneous_homogenize _, ?_⟩
  simp only [← hfp, hab, Polynomial.homogenize_add, sq]
  rw [two_mul, Polynomial.homogenize_mul _ _ (by omega) (by omega),
    Polynomial.homogenize_mul _ _ (by omega) (by omega)]

end MvPolynomial
