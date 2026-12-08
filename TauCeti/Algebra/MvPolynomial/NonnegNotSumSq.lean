/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.ChoiLam
import TauCeti.Algebra.MvPolynomial.Motzkin
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.Rename

/-!
# Nonnegative forms that are not sums of squares

This file proves the negative half of Hilbert's 1888 theorem
(`TauCeti.exists_nonneg_isHomogeneous_not_isSumSq`): if `n ≥ 3` and `2d ≥ 6`, or `n ≥ 4` and
`2d ≥ 4`, some form of degree `2d` in `n` variables is nonnegative and not a sum of squares. The
coefficients lie in any commutative ring with a compatible strict linear order, such as `ℝ`.

The two base cases are the Motzkin form `x⁴y² + x²y⁴ + z⁶ − 3x²y²z²` (`TauCeti.motzkinForm`), of
degree `6` in three variables, and the Choi–Lam quartic `x²y² + x²z² + y²z² + w⁴ − 4xyzw`
(`TauCeti.choiLamQ`), of degree `4` in four variables. Two reductions raise the degree and the
number of variables (`TauCeti.exists_nonneg_isHomogeneous_not_isSumSq_of_le`):

* multiplying by the square of a monomial keeps a form nonnegative and raises its degree, and it
  does not make it a sum of squares (`MvPolynomial.isSumSq_monomial_sq_mul_iff`, which rests on
  Reznick's theorem on Newton polytopes, `MvPolynomial.two_smul_exponentVector_mem_newtonPolytope`);
* renaming the variables into a larger set of variables keeps a form nonnegative and of the same
  degree, and it does not make it a sum of squares (`MvPolynomial.isSumSq_rename_iff`).

## Main results

* `TauCeti.exists_nonneg_isHomogeneous_not_isSumSq_of_le`: a nonnegative form that is not a sum of
  squares yields one in every larger degree and number of variables.
* `TauCeti.exists_nonneg_isHomogeneous_not_isSumSq`: the negative half of Hilbert's theorem.

## References

* D. Hilbert, *Über die Darstellung definiter Formen als Summe von Formenquadraten*, Math. Ann. 32
  (1888), 342–350.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §2, §3a.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Over a formally real commutative ring with a compatible linear order, from a nonnegative form
`g` of degree `2e` in `m` variables that is not a sum of squares, the renaming of `(xᵢ^(d − e))² g`
into `n ≥ m` variables is a nonnegative form of degree `2d ≥ 2e` that is not a sum of squares. -/
theorem exists_nonneg_isHomogeneous_not_isSumSq_of_le [IsOrderedRing R] [IsFormallyReal R]
    {m e : ℕ}
    {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous (2 * e)) (hnn : ∀ x, 0 ≤ eval x g)
    (hns : ¬ IsSumSq g) (i : Fin m) {n d : ℕ} (hn : m ≤ n) (hd : e ≤ d) :
    ∃ f : MvPolynomial (Fin n) R,
      f.IsHomogeneous (2 * d) ∧ (∀ x : Fin n → R, 0 ≤ eval x f) ∧ ¬ IsSumSq f := by
  refine ⟨rename (Fin.castLE hn) ((X i ^ (d - e)) ^ 2 * g), ?_, fun x ↦ ?_, ?_⟩
  · convert (((isHomogeneous_X_pow i (d - e)).pow 2).mul hg).rename_isHomogeneous using 1
    omega
  · rw [eval_rename, eval_mul, eval_pow]
    exact mul_nonneg (sq_nonneg _) (hnn _)
  · rwa [isSumSq_rename_iff (Fin.castLE_injective hn), X_pow_eq_monomial,
      isSumSq_monomial_sq_mul_iff]

/-- **Hilbert's 1888 theorem, the negative half.** If `n ≥ 3` and `d ≥ 3`, or `n ≥ 4` and `d ≥ 2`,
some form of degree `2d` in `n` variables is nonnegative and not a sum of squares (Hilbert 1888;
Reznick 2000, §3a). The coefficients lie in any commutative ring with a compatible strict linear
order, such as `ℝ`. The form is `x₀^(2k)` times the Motzkin form
`x⁴y² + x²y⁴ + z⁶ − 3x²y²z²` or the Choi–Lam quartic `x²y² + x²z² + y²z² + w⁴ − 4xyzw`. -/
theorem exists_nonneg_isHomogeneous_not_isSumSq [IsStrictOrderedRing R] {n d : ℕ}
    (h : (3 ≤ n ∧ 3 ≤ d) ∨ (4 ≤ n ∧ 2 ≤ d)) :
    ∃ f : MvPolynomial (Fin n) R,
      f.IsHomogeneous (2 * d) ∧ (∀ x : Fin n → R, 0 ≤ eval x f) ∧ ¬ IsSumSq f := by
  rcases h with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · exact exists_nonneg_isHomogeneous_not_isSumSq_of_le (e := 3) (isHomogeneous_motzkinForm R)
      eval_motzkinForm_nonneg not_isSumSq_motzkinForm 0 hn hd
  · exact exists_nonneg_isHomogeneous_not_isSumSq_of_le (e := 2) (isHomogeneous_choiLamQ R)
      eval_choiLamQ_nonneg not_isSumSq_choiLamQ 0 hn hd

end TauCeti
