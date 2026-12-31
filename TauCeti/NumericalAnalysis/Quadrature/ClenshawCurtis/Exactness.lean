/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ExtremaInterpolation
public import TauCeti.NumericalAnalysis.Quadrature.ClenshawCurtis.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Integral

/-!
# Sharp polynomial exactness of Clenshaw–Curtis quadrature

For order `n ≠ 0`, the Clenshaw–Curtis sum on a Chebyshev polynomial integrates its alias on the
quadrature nodes. The aliased index is within the degree of polynomial exactness. Distinct even
Chebyshev polynomials have distinct integrals over `[-1, 1]`, and the odd ones integrate to zero.
Thus the rule fails precisely on even Chebyshev modes above the interpolation degree. The first
such mode gives the sharp cutoff for exactness on all polynomials.

## Main results

* `TauCeti.sum_ccWeight_mul_eval_T_eq_integral_chebyshevAlias`: for `n ≠ 0`, the rule integrates the
  aliased Chebyshev polynomial.
* `TauCeti.integral_eq_sum_ccWeight_mul_eval_T_iff`: the characterization of exact Chebyshev modes.
* `TauCeti.forall_integral_eq_sum_ccWeight_mul_iff`: the sharp polynomial degree of exactness.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 4.1
  (aliasing) and (19.6) (integrals of Chebyshev polynomials).
-/

public section

open Polynomial Finset

namespace TauCeti

/-- For `n ≠ 0`, the Clenshaw–Curtis rule on `T_k` gives the integral of the aliased Chebyshev
polynomial. -/
theorem sum_ccWeight_mul_eval_T_eq_integral_chebyshevAlias {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    ∑ j, ccWeight n j * (Chebyshev.T ℝ k).eval (ccNode n j) =
      ∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ (chebyshevAlias n k : ℕ)).eval x := by
  have hdeg : (Chebyshev.T ℝ (chebyshevAlias n k : ℕ)).natDegree ≤ n := by
    simpa only [Chebyshev.natDegree_T, Int.natAbs_natCast] using chebyshevAlias_le hn k
  rw [integral_eq_sum_ccWeight_mul hdeg]
  exact sum_congr rfl fun j _ ↦ by
    rw [ccNode_def, eval_T_node_eq_eval_T_chebyshevAlias_node n k]

/-- For `n ≠ 0`, the `(n + 1)`-point Clenshaw–Curtis rule is exact on `T_k` exactly when
`k ≤ n` or `k` is odd. -/
theorem integral_eq_sum_ccWeight_mul_eval_T_iff {n k : ℕ} (hn : n ≠ 0) :
    (∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval x) =
      ∑ j, ccWeight n j * (Chebyshev.T ℝ k).eval (ccNode n j) ↔ k ≤ n ∨ Odd k := by
  refine ⟨?_, ?_⟩
  · intro h
    by_contra! hkn
    obtain ⟨hlt, hke⟩ := hkn
    have hm : chebyshevAlias n k < k := (chebyshevAlias_le hn k).trans_lt hlt
    rw [sum_ccWeight_mul_eval_T_eq_integral_chebyshevAlias hn, integral_chebyshevT,
      integral_chebyshevT, ite_eq_left hke] at h
    split_ifs at h
    · simp only [div_eq_mul_inv] at h
      have hden := inv_injective (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h)
      have hsq : (chebyshevAlias n k : ℝ) ^ 2 < (k : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (by exact_mod_cast hm) (by positivity) two_ne_zero
      linarith
    · have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      exact div_ne_zero (by norm_num) (by nlinarith) h
  · rintro (hk | hk)
    · apply integral_eq_sum_ccWeight_mul
      simpa only [Chebyshev.natDegree_T, Int.natAbs_natCast] using hk
    · rw [sum_ccWeight_mul_eval_T_of_odd hn hk, integral_chebyshevT,
        ite_eq_right (Nat.not_even_iff_odd.mpr hk)]

/-- For `n ≠ 0`, the degree of exactness of the `(n + 1)`-point Clenshaw–Curtis rule is `n + 1`
when `n` is even and `n` when `n` is odd. -/
theorem forall_integral_eq_sum_ccWeight_mul_iff {n d : ℕ} (hn : n ≠ 0) :
    (∀ p : ℝ[X], p.natDegree ≤ d →
      (∫ x in (-1 : ℝ)..1, p.eval x) = ∑ j, ccWeight n j * p.eval (ccNode n j)) ↔
      d ≤ if Even n then n + 1 else n := by
  let cutoff := if Even n then n + 1 else n
  refine ⟨?_, ?_⟩
  · intro h
    by_contra! hd
    have hnext : Even (cutoff + 1) ∧ n < cutoff + 1 := by
      by_cases he : Even n
      · simpa [cutoff, he, add_assoc] using he.add even_two
      · simp [cutoff, he, Nat.even_add_one]
    have hdeg : (Chebyshev.T ℝ (cutoff + 1 : ℕ)).natDegree ≤ d := by
      simpa only [Chebyshev.natDegree_T, Int.natAbs_natCast] using Nat.succ_le_of_lt hd
    exact ((integral_eq_sum_ccWeight_mul_eval_T_iff hn).1 (h _ hdeg)).elim
      (not_le_of_gt hnext.2) (Nat.not_odd_iff_even.mpr hnext.1)
  · intro hd p hp
    by_cases he : Even n
    · exact integral_eq_sum_ccWeight_mul_of_even hn he (hp.trans (by simpa [he] using hd))
    · exact integral_eq_sum_ccWeight_mul (hp.trans (by simpa [he] using hd))

end TauCeti
