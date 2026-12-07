/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.MvPolynomial.ChoiLam
import TauCeti.Algebra.MvPolynomial.Motzkin
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# Nonnegative forms that are not sums of squares

This file proves the negative half of Hilbert's 1888 theorem
(`TauCeti.exists_nonneg_isHomogeneous_not_isSumSq`): if `n ≥ 3` and `2d ≥ 6`, or `n ≥ 4` and
`2d ≥ 4`, some form of degree `2d` in `n` variables is nonnegative and not a sum of squares. The
coefficients lie in any ordered ring, such as `ℝ`.

The two base cases are the Motzkin form `x⁴y² + x²y⁴ + z⁶ − 3x²y²z²` (`TauCeti.motzkinForm`), of
degree `6` in three variables, and the Choi–Lam quartic `x²y² + x²z² + y²z² + w⁴ − 4xyzw`
(`TauCeti.choiLamQ`), of degree `4` in four variables. Two reductions raise the degree and the
number of variables:

* multiplying by the square of a variable keeps a form nonnegative and adds `2` to its degree, and
  it does not make it a sum of squares (`MvPolynomial.isSumSq_X_sq_mul_iff`): if
  `x₀² g = ∑ₖ hₖ²`, Reznick's theorem on Newton polytopes puts twice every exponent of every `hₖ`
  among exponents whose `x₀`-entry is at least `2`, so `x₀` divides every `hₖ` and cancelling
  `x₀²` writes `g` as a sum of squares;
* renaming the variables into a larger set of variables keeps a form nonnegative and of the same
  degree, and it does not make it a sum of squares (`MvPolynomial.isSumSq_rename_iff`).

## Main results

* `MvPolynomial.isSumSq_X_sq_mul_iff`: over a formally real coefficient semiring, `x² g` is a sum
  of squares exactly when `g` is.
* `TauCeti.exists_nonneg_isHomogeneous_not_isSumSq`: the negative half of Hilbert's theorem.

## References

* D. Hilbert, *Über die Darstellung definiter Formen als Summe von Formenquadraten*, Math. Ann. 32
  (1888), 342–350.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §2, §3a.
-/

public section

open Finset

namespace MvPolynomial

open TauCeti

variable {σ R : Type*} [CommSemiring R]

/-- Over a formally real coefficient semiring, such as `ℝ`, `x² g` is a sum of squares exactly when
`g` is. If `x² g = ∑ₖ hₖ²`, twice every exponent of every `hₖ` lies in the Newton polytope of
`x² g`, where the exponent of `x` is at least `2`; so `x` divides every `hₖ`, and cancelling `x²`
makes `g` a sum of squares. -/
theorem isSumSq_X_sq_mul_iff [IsFormallyReal R] {i : σ} {g : MvPolynomial σ R} :
    IsSumSq (X i ^ 2 * g) ↔ IsSumSq g := by
  classical
  refine ⟨fun h ↦ ?_, fun hg ↦ (IsSquare.sq (X i)).isSumSq.mul hg⟩
  obtain ⟨m, q, hq⟩ := isSumSq_iff_exists_eq_sum_sq.1 h
  -- The exponents of `x² g` lie in the half-space `{v | 2 ≤ v i}`, and so does its Newton polytope.
  have hC : Convex ℝ {v : σ → ℝ | 2 ≤ v i} :=
    convex_halfSpace_ge (LinearMap.proj i : (σ → ℝ) →ₗ[ℝ] ℝ).isLinear 2
  have hN : newtonPolytope (X i ^ 2 * g) ⊆ {v | 2 ≤ v i} := by
    refine (newtonPolytope_subset_iff hC).2 fun β hβ ↦ ?_
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul'] at hβ
    split_ifs at hβ with hle
    · simpa [exponentVector_apply] using (Nat.cast_le (α := ℝ)).2 (Finsupp.single_le_iff.1 hle)
    · exact absurd rfl hβ
  -- Hence every exponent of every `q k` has `i`-th entry at least `1`, and `x` divides `q k`.
  have hdvd (k : Fin m) : X i * (q k).divMonomial (Finsupp.single i 1) = q k := by
    suffices hmod : (q k).modMonomial (Finsupp.single i 1) = 0 by
      conv_rhs => rw [← divMonomial_add_modMonomial_single (q k) i, hmod, add_zero]
    ext β
    by_cases hβ : Finsupp.single i 1 ≤ β
    · rw [coeff_modMonomial_of_le _ hβ]
      rfl
    · rw [coeff_modMonomial_of_not_le _ hβ]
      refine notMem_support_iff.1 fun hmem ↦ hβ ?_
      have h2 := hN (hq ▸ two_smul_exponentVector_mem_newtonPolytope univ q (mem_univ k) hmem)
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, exponentVector_apply, smul_eq_mul] at h2
      exact Finsupp.single_le_iff.2 (by exact_mod_cast (by linarith : (1 : ℝ) ≤ β i))
  have hg : X i ^ 2 * g = X i ^ 2 * ∑ k, (q k).divMonomial (Finsupp.single i 1) ^ 2 := by
    rw [hq, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [← hdvd k]
    ring
  have hreg : IsLeftRegular (X i ^ 2 : MvPolynomial σ R) := by
    rw [X_pow_eq_monomial]
    exact isRegular_one.monomial.left
  rw [hreg hg]
  exact IsSumSq.sum_sq _ _

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- From a nonnegative form `g` of degree `2e` in `m` variables that is not a sum of squares, the
renaming of `(x²)^(d − e) g` into `n ≥ m` variables is a nonnegative form of degree `2d ≥ 2e` that
is not a sum of squares. -/
private theorem exists_nonneg_isHomogeneous_not_isSumSq_of_le {m e : ℕ}
    {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous (2 * e)) (hnn : ∀ x, 0 ≤ eval x g)
    (hns : ¬ IsSumSq g) (i : Fin m) {n d : ℕ} (hn : m ≤ n) (hd : e ≤ d) :
    ∃ f : MvPolynomial (Fin n) R,
      f.IsHomogeneous (2 * d) ∧ (∀ x : Fin n → R, 0 ≤ eval x f) ∧ ¬ IsSumSq f := by
  refine ⟨rename (Fin.castLE hn) ((X i ^ 2) ^ (d - e) * g), ?_, fun x ↦ ?_, ?_⟩
  · convert (((isHomogeneous_X_pow i 2).pow (d - e)).mul hg).rename_isHomogeneous using 1
    omega
  · rw [eval_rename, eval_mul, eval_pow, eval_pow, eval_X]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (hnn _)
  · rw [isSumSq_rename_iff (Fin.castLE_injective hn)]
    induction d - e with
    | zero => simpa using hns
    | succ k ih => rwa [pow_succ', mul_assoc, isSumSq_X_sq_mul_iff]

/-- **Hilbert's 1888 theorem, the negative half.** If `n ≥ 3` and `d ≥ 3`, or `n ≥ 4` and `d ≥ 2`,
some form of degree `2d` in `n` variables is nonnegative and not a sum of squares (Hilbert 1888;
Reznick 2000, §3a). The coefficients lie in any ordered ring, such as `ℝ`. The form is `x₀^(2k)`
times the Motzkin form `x⁴y² + x²y⁴ + z⁶ − 3x²y²z²` or the Choi–Lam quartic
`x²y² + x²z² + y²z² + w⁴ − 4xyzw`. -/
theorem exists_nonneg_isHomogeneous_not_isSumSq {n d : ℕ}
    (h : (3 ≤ n ∧ 3 ≤ d) ∨ (4 ≤ n ∧ 2 ≤ d)) :
    ∃ f : MvPolynomial (Fin n) R,
      f.IsHomogeneous (2 * d) ∧ (∀ x : Fin n → R, 0 ≤ eval x f) ∧ ¬ IsSumSq f := by
  rcases h with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · exact exists_nonneg_isHomogeneous_not_isSumSq_of_le (e := 3) (isHomogeneous_motzkinForm R)
      eval_motzkinForm_nonneg not_isSumSq_motzkinForm 0 hn hd
  · exact exists_nonneg_isHomogeneous_not_isSumSq_of_le (e := 2) (isHomogeneous_choiLamQ R)
      eval_choiLamQ_nonneg not_isSumSq_choiLamQ 0 hn hd

end TauCeti
