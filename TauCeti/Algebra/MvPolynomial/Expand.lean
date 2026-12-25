/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.FieldTheory.IsRealClosed.Basic
import TauCeti.Algebra.Ring.Semireal

/-!
# Expansion by an even exponent: sums of squares and positivity

`MvPolynomial.expand p f` substitutes `X i ^ p` for every variable `X i` of `f`. For even `p` it
links polynomials on the nonnegative orthant to even polynomials on the whole space:

* if every coefficient of `f` is a sum of squares, then `expand p f` is a sum of squares, because
  the monomial `c x^α` becomes `c (x^{(p / 2) α})²` (`MvPolynomial.isSumSq_expand`);
* over a real closed field such as `ℝ`, `expand p f` is positive at every nonzero point exactly
  when `f` is positive at every nonzero point of the nonnegative orthant, because the `p`-th powers
  are exactly the nonnegative elements (`MvPolynomial.forall_pos_eval_expand_iff`).

For `p = 2` these are the two steps that pass between an even form `g(x) = f(x₁², …, xₙ²)` and
the form `f` on the standard simplex. The second turns positivity of `g` away from the origin into
positivity of `f` on the simplex, the hypothesis of Pólya's theorem. The first turns its
conclusion, that `(y₁ + ⋯ + yₙ)^N f` has nonnegative coefficients, into a representation of
`expand 2 ((y₁ + ⋯ + yₙ)^N f) = (x₁² + ⋯ + xₙ²)^N g` as a sum of squares, since nonnegative elements
of a real closed field are squares.

## Main results

* `MvPolynomial.isSumSq_expand`: for even `p`, `expand p f` is a sum of squares when every
  coefficient of `f` is.
* `MvPolynomial.forall_pos_eval_expand_iff`: over a real closed field and for even `p ≠ 0`,
  `expand p f` is positive away from the origin iff `f` is positive at the nonzero points with
  nonnegative coordinates.

## References

* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §6.
-/

public section

namespace MvPolynomial

variable {σ R : Type*}

/-- For even `p`, if every coefficient of `f` is a sum of squares, then so is `expand p f`: the
monomial `c x^α` of `f` becomes `c (x^{(p / 2) α})²`. -/
theorem isSumSq_expand [CommSemiring R] {p : ℕ} (hp : Even p) {f : MvPolynomial σ R}
    (hf : ∀ α, IsSumSq (f.coeff α)) : IsSumSq (expand p f) := by
  obtain ⟨k, rfl⟩ := hp
  rw [f.as_sum, map_sum]
  refine IsSumSq.sum fun α _ => ?_
  have h : monomial ((k + k) • α) (f.coeff α) = C (f.coeff α) * monomial (k • α) 1 ^ 2 := by
    rw [sq, monomial_mul_monomial, C_mul_monomial, add_smul, mul_one, mul_one]
  rw [expand_monomial, h]
  exact ((hf α).map C).mul (IsSquare.sq _).isSumSq

/-- Over a real closed field and for even `p ≠ 0`, `expand p f` is positive at every nonzero point
exactly when `f` is positive at every nonzero point with nonnegative coordinates: the `p`-th powers
`x ^ p` of the nonzero points `x` are exactly these points. -/
theorem forall_pos_eval_expand_iff [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {p : ℕ} (hp : Even p) (hp0 : p ≠ 0) {f : MvPolynomial σ R} :
    (∀ x : σ → R, x ≠ 0 → 0 < eval x (expand p f)) ↔
      ∀ y : σ → R, 0 ≤ y → y ≠ 0 → 0 < eval y f := by
  simp only [eval_expand]
  refine ⟨fun h y hy0 hy => ?_, fun h x hx => h _ (fun i => hp.pow_nonneg (x i)) fun h0 => ?_⟩
  · choose r hr using fun i => IsRealClosed.exists_eq_pow_of_nonneg (hy0 i) hp0
    obtain rfl : y = r ^ p := funext fun i => by simp [hr i]
    exact h r fun hr0 => hy (by simp [hr0, zero_pow hp0])
  · exact hx (funext fun i => pow_eq_zero_iff hp0 |>.1 (by simpa using congr_fun h0 i))

end MvPolynomial
