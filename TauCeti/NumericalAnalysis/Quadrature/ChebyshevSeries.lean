/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Integral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Convergence

/-!
# Quadrature errors in terms of Chebyshev coefficients

A quadrature rule on `[-1, 1]` with weights `w_j` and nodes `x_j` has the error
`E(f) = ∫_{-1}^{1} f - ∑ w_j f(x_j)`. If `f` is continuous on `[-1, 1]`, its Chebyshev coefficients
`a_k` are absolutely summable and the nodes lie in `[-1, 1]`, then the Chebyshev series of `f` may
be integrated and evaluated term by term, so that `E(f) = ∑ a_k E(T_k)`. If the rule is also exact
on `T_k` for even `k < 2s` and vanishes on `T_k` for odd `k`, then only even `k ≥ 2s` contribute.
For nonnegative weights with sum `2`, `|E(T_k)| ≤ 2/15 + 2 = 32/15` for `k ≥ 4`, because
`∫_{-1}^{1} T_k` is `2/(1 - k²)` for even `k` and `0` for odd `k`.

## Main results

* `ContinuousOn.hasSum_smul_chebyshevCoeff_integral_sub_sum`: the error of a rule with nodes in
  `[-1, 1]` is the sum of the errors on the `T_k` weighted by the Chebyshev coefficients.
* `ContinuousOn.norm_integral_sub_sum_smul_le_mul_tsum`: the error of a rule that vanishes on
  `T_k` for odd `k` and is exact for even `k < 2s`, in terms of the `‖a_k‖` for even `k ≥ 2s`.
* `TauCeti.abs_integral_chebyshevT_sub_sum_le`: the error of a rule with nonnegative weights of
  sum `2` and nodes in `[-1, 1]` on `T_k`, `k ≥ 4`, is at most `32/15`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 19.3,
  (19.6)–(19.7). The lemmas here are steps towards the bounds of that theorem.
-/

public section

open Polynomial Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {ι : Type*} [Fintype ι]

/-- **The error of a quadrature rule as a Chebyshev series.** Let `f` be continuous on `[-1, 1]`
with absolutely summable Chebyshev coefficients `a_k`, and let a rule have weights `w_j` and nodes
`x_j ∈ [-1, 1]`. Then its error `∫_{-1}^{1} f - ∑ w_j f(x_j)` is the sum of `E(T_k) a_k`, where
`E(T_k) = ∫_{-1}^{1} T_k - ∑ w_j T_k(x_j)` is the error on the Chebyshev polynomial `T_k`. -/
theorem _root_.ContinuousOn.hasSum_smul_chebyshevCoeff_integral_sub_sum [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc (-1) 1)) (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖)
    (w x : ι → ℝ) (hx : ∀ j, x j ∈ Icc (-1) 1) :
    HasSum (fun k : ℕ ↦ ((∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t) -
        ∑ j, w j * (Chebyshev.T ℝ k).eval (x j)) • chebyshevCoeff f k)
      ((∫ t in (-1 : ℝ)..1, f t) - ∑ j, w j • f (x j)) := by
  -- Integrate the Chebyshev series term by term, dominated by the coefficient norms.
  have hI : HasSum (fun k : ℕ ↦ (∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t) • chebyshevCoeff f k)
      (∫ t in (-1 : ℝ)..1, f t) := by
    have h := intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun (k : ℕ) (t : ℝ) ↦ (Chebyshev.T ℝ k).eval t • chebyshevCoeff f k) (f := f)
      (μ := MeasureTheory.volume) (a := -1) (b := 1) (fun k _ ↦ ‖chebyshevCoeff f k‖)
      (fun k ↦ ((Polynomial.continuous _).smul continuous_const).aestronglyMeasurable)
      (fun k ↦ .of_forall fun t ht ↦ by
        rw [uIoc_of_le (by norm_num)] at ht
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 (Ioc_subset_Icc_self ht))))
      (.of_forall fun _ _ ↦ hs) intervalIntegrable_const
      (.of_forall fun t ht ↦ by
        rw [uIoc_of_le (by norm_num)] at ht
        exact hf.hasSum_chebyshevCoeff_of_summable hs.of_norm (Ioc_subset_Icc_self ht))
    simpa only [intervalIntegral.integral_smul_const] using h
  -- The rule is a finite combination of point values of the series.
  have hQ : HasSum (fun k : ℕ ↦ (∑ j, w j * (Chebyshev.T ℝ k).eval (x j)) • chebyshevCoeff f k)
      (∑ j, w j • f (x j)) := by
    have h := hasSum_sum (s := Finset.univ) fun j _ ↦
      (hf.hasSum_chebyshevCoeff_of_summable hs.of_norm (hx j)).const_smul (w j)
    simpa only [Finset.sum_smul, smul_smul] using h
  simpa only [sub_smul] using hI.sub hQ

/-- Let `f` be continuous on `[-1, 1]` with absolutely summable Chebyshev coefficients `a_k`. Let a
rule with nodes in `[-1, 1]` be exact on `T_k` for even `k < 2s`, vanish on `T_k` for odd `k`, and
have error at most `D` on `T_k` for even `k ≥ 2s`. Then its error on `f` is at most `D` times the
sum of `‖a_k‖` over the even `k ≥ 2s`. -/
theorem _root_.ContinuousOn.norm_integral_sub_sum_smul_le_mul_tsum [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) {w x : ι → ℝ}
    (hx : ∀ j, x j ∈ Icc (-1) 1) {s : ℕ} {D : ℝ}
    (hexact : ∀ i < s, ∑ j, w j * (Chebyshev.T ℝ (2 * i : ℕ)).eval (x j) =
      ∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ (2 * i : ℕ)).eval t)
    (hodd : ∀ k : ℕ, Odd k → ∑ j, w j * (Chebyshev.T ℝ k).eval (x j) = 0)
    (hD : ∀ i, |(∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ (2 * (i + s) : ℕ)).eval t) -
      ∑ j, w j * (Chebyshev.T ℝ (2 * (i + s) : ℕ)).eval (x j)| ≤ D) :
    ‖(∫ t in (-1 : ℝ)..1, f t) - ∑ j, w j • f (x j)‖ ≤
      D * ∑' i, ‖chebyshevCoeff f (2 * (i + s))‖ := by
  have hinj : Function.Injective fun i ↦ 2 * (i + s) := fun i j hij ↦ by simpa using hij
  have h := (hinj.hasSum_iff fun k hk ↦ ?_).2
    (hf.hasSum_smul_chebyshevCoeff_integral_sub_sum hs w x hx)
  · refine h.norm_le_of_bounded ((hs.comp_injective hinj).hasSum.mul_left D) fun i ↦ ?_
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs]
    gcongr
    exact hD i
  · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · rw [hexact i (lt_of_not_ge fun hsi ↦ hk ⟨i - s, by simp only; omega⟩), sub_self, zero_smul]
    · rw [hodd _ (odd_two_mul_add_one i), integral_chebyshevT, ite_eq_right (by simp), sub_zero,
        zero_smul]

/-- On a Chebyshev polynomial `T_k`, `k ≥ 4`, a rule with nonnegative weights summing to `2` and
nodes in `[-1, 1]` has error at most `2/15 + 2 = 32/15`. -/
theorem abs_integral_chebyshevT_sub_sum_le {w x : ι → ℝ} (hx : ∀ j, x j ∈ Icc (-1) 1)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 2) {k : ℕ} (hk4 : 4 ≤ k) :
    |(∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t) - ∑ j, w j * (Chebyshev.T ℝ k).eval (x j)| ≤
      32 / 15 := by
  have hI : |∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t| ≤ 2 / 15 := by
    have hk2 : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
      nlinarith
    rw [integral_chebyshevT]
    split_ifs
    · rw [abs_div, abs_two, abs_of_neg (by linarith),
        div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    · norm_num
  have hQ : |∑ j, w j * (Chebyshev.T ℝ k).eval (x j)| ≤ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← hsum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hw j)]
    exact mul_le_of_le_one_right (hw j)
      (Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 (hx j)))
  linarith [abs_sub (∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t)
    (∑ j, w j * (Chebyshev.T ℝ k).eval (x j))]

end TauCeti
