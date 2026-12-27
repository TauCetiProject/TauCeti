/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Complex.Approximation.BernsteinEllipse
public import TauCeti.NumericalAnalysis.Quadrature.ClenshawCurtis
public import TauCeti.NumericalAnalysis.Quadrature.Gauss.Symmetry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Approximation.Chebyshev.Coeff
import TauCeti.Analysis.Complex.Approximation.Chebyshev.Projection
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Integral
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.NumericalAnalysis.Quadrature.ChebyshevSeries

/-!
# Quadrature errors for analytic integrands

A quadrature rule on `[-1, 1]` with weights `w_j` and nodes `x_j` has the error
`E(f) = ∫_{-1}^{1} f - ∑ w_j f(x_j)`. If `f` is continuous on `[-1, 1]` with absolutely summable
Chebyshev coefficients `a_k` and the nodes lie in `[-1, 1]`, then `E(f) = ∑ a_k E(T_k)`
(`ContinuousOn.hasSum_smul_chebyshevCoeff_integral_sub_sum`).

Suppose the rule has nonnegative weights and nodes in `[-1, 1]`, is exact on `T_k` for `k ≤ d`
and vanishes on `T_k` for odd `k`, as a symmetric rule does. Then only even `k > d` contribute.
For `k ≥ 4` each has `|E(T_k)| ≤ 2/15 + 2 = 32/15` by `∫_{-1}^{1} T_k = 2/(1 - k²)` and the weights
summing to `2`. For `d < 2` we require the same bound on `T_2` separately.
If moreover `f` is complex differentiable and bounded by `M` on the Bernstein
ellipse `E_ρ`, `ρ > 1`, then `‖a_k‖ ≤ 2 M ρ⁻ᵏ`, and summing over the even `k > d` gives

`‖E(f)‖ ≤ (64/15) M / (ρ^{d-1} (ρ² - 1))`.

Here `d - 1` denotes natural number subtraction.
For the `(n + 1)`-point Clenshaw–Curtis rule, `n ≥ 2`, this is Trefethen's geometric rate
`(64/15) M ρ^{1-n} / (ρ² - 1)`. For the `(n + 1)`-point Gauss–Legendre rule, exactness through
degree `2n + 1` gives `(64/15) M ρ^{-2n} / (ρ² - 1)`. This includes the one-point rule
`f ↦ 2 f(0)`, whose error on `T_2` is `4/3`.

## Main results

* `TauCeti.norm_integral_sub_sum_smul_le_of_differentiableOn_bernsteinEllipse`: the geometric
  bound for a positive rule exact through degree `d` and vanishing on odd `T_k`.
  Only when `d < 2` is the additional bound `|E(T_2)| ≤ 32/15` required.
* `TauCeti.norm_integral_sub_sum_ccWeight_smul_le_of_differentiableOn_bernsteinEllipse`: the
  geometric rate of Clenshaw–Curtis quadrature for analytic integrands.
* `TauCeti.norm_integral_sub_gaussLegendre_le_of_differentiableOn_bernsteinEllipse`:
  the geometric rate of Gauss–Legendre quadrature for analytic integrands.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 19.3,
  (19.6)–(19.8).
* L. N. Trefethen, *Is Gauss quadrature better than Clenshaw–Curtis?*, SIAM Review 50
  (2008), Theorem 4.5, (4.14).
-/

public section

noncomputable section

open Polynomial Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {ι : Type*} [Fintype ι]

/-- The final estimate of the geometric series over the even degrees `2 (j + s) > d`:
`(64/15) M ρ^{-2s} / (1 - ρ⁻²) ≤ (64/15) M / (ρ^{d-1} (ρ² - 1))`. -/
private theorem geometric_tail_le {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M) {d s : ℕ}
    (hs : d + 1 ≤ 2 * s) :
    64 / 15 * M / ρ ^ (2 * s) * (1 - (ρ ^ 2)⁻¹)⁻¹ ≤ 64 / 15 * M / (ρ ^ (d - 1) * (ρ ^ 2 - 1)) := by
  have hρ2 : 0 < ρ ^ 2 - 1 := by nlinarith
  have hpow : ρ ^ (d - 1) * ρ ^ 2 ≤ ρ ^ (2 * s) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hρ.le (by omega)
  have h1 : (1 - (ρ ^ 2)⁻¹)⁻¹ = ρ ^ 2 / (ρ ^ 2 - 1) := by
    field_simp
  rw [h1, div_mul_div_comm, mul_comm (ρ ^ (2 * s)), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc 64 / 15 * M * ρ ^ 2 * (ρ ^ (d - 1) * (ρ ^ 2 - 1))
      = 64 / 15 * M * (ρ ^ 2 - 1) * (ρ ^ (d - 1) * ρ ^ 2) := by ring
    _ ≤ 64 / 15 * M * (ρ ^ 2 - 1) * ρ ^ (2 * s) := by gcongr
    _ = 64 / 15 * M * ((ρ ^ 2 - 1) * ρ ^ (2 * s)) := by ring

/-- **Quadrature errors for analytic integrands** (Trefethen, Theorem 19.3). Let a rule on
`[-1, 1]` have nonnegative weights `w_j` and nodes `x_j ∈ [-1, 1]`, be exact on the Chebyshev
polynomials `T_k` of degree `k ≤ d`, and vanish on `T_k` for every odd `k`, as every rule with
symmetric nodes and weights does. When `d < 2`, suppose also that the absolute error on `T_2`
is at most `32/15`. If `f` is complex differentiable and bounded by `M` on the
Bernstein ellipse `E_ρ`, `ρ > 1`, then the error of the rule on `f` is at most
`(64/15) M / (ρ^{d-1} (ρ² - 1))`, with `d - 1` truncated at zero. -/
theorem norm_integral_sub_sum_smul_le_of_differentiableOn_bernsteinEllipse [NormedSpace ℂ E]
    {f : ℂ → E} {ρ M : ℝ} (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) {d : ℕ} {w x : ι → ℝ}
    (hx : ∀ j, x j ∈ Icc (-1) 1) (hw : ∀ j, 0 ≤ w j)
    (hexact : ∀ k ≤ d, ∑ j, w j * (Chebyshev.T ℝ k).eval (x j) =
      ∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t)
    (hodd : ∀ k : ℕ, Odd k → ∑ j, w j * (Chebyshev.T ℝ k).eval (x j) = 0)
    (h₂ : d < 2 → |(∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ 2).eval t) -
      ∑ j, w j * (Chebyshev.T ℝ 2).eval (x j)| ≤ 32 / 15) :
    ‖(∫ t in (-1 : ℝ)..1, f t) - ∑ j, w j • f (x j)‖ ≤
      64 / 15 * M / (ρ ^ (d - 1) * (ρ ^ 2 - 1)) := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans
    (hM _ (ofReal_mem_bernsteinEllipse_of_mem_Icc (x := 0) hρ (by norm_num)))
  have hsum : ∑ j, w j = 2 := by
    have h := hexact 0 (Nat.zero_le d)
    norm_num at h
    exact h
  have hcont := continuousOn_ofReal_of_differentiableOn_bernsteinEllipse hρ hf
  -- Only the even degrees `2 (j + s) > d` contribute, where `s = d / 2 + 1`.
  set s := d / 2 + 1
  have h := hcont.norm_integral_sub_sum_smul_le_mul_tsum (s := s) (D := 32 / 15)
    (summable_norm_chebyshevCoeff_of_differentiableOn_bernsteinEllipse hρ hf) hx
    (fun i hi ↦ hexact _ (by omega)) hodd
    fun i ↦ by
      by_cases hi : 4 ≤ 2 * (i + s)
      · exact abs_integral_chebyshevT_sub_sum_le hx hw hsum hi
      rw [show 2 * (i + s) = 2 by omega]
      simpa only [Nat.cast_ofNat] using h₂ (by omega)
  -- Bound the remaining terms by a geometric series in `ρ⁻²`.
  have hle (i : ℕ) : ‖chebyshevCoeff (fun t : ℝ ↦ f t) (2 * i)‖ ≤ 2 * M / (ρ ^ 2) ^ i := by
    refine (norm_chebyshevCoeff_le_of_differentiableOn_bernsteinEllipse hρ hf hM _).trans ?_
    rw [← pow_mul]
    gcongr
    split_ifs <;> norm_num
  have ht := tsum_nat_add_le_of_le_div_pow (one_lt_pow₀ hρ two_ne_zero)
    (fun _ ↦ norm_nonneg _) hle s
  refine h.trans (le_trans ?_ (geometric_tail_le hρ hM₀ (s := s) (by omega)))
  linear_combination (32 / 15) * ht

/-- **Clenshaw–Curtis quadrature for analytic integrands** (Trefethen, Theorem 19.3, (19.7)). If
`f` is complex differentiable and bounded by `M` on the Bernstein ellipse `E_ρ`, `ρ > 1`, then for
`n ≥ 2` the error of the `(n + 1)`-point Clenshaw–Curtis rule on `f` is at most
`(64/15) M ρ^{1-n} / (ρ² - 1)`. -/
theorem norm_integral_sub_sum_ccWeight_smul_le_of_differentiableOn_bernsteinEllipse
    [NormedSpace ℂ E] {f : ℂ → E} {ρ M : ℝ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖(∫ t in (-1 : ℝ)..1, f t) - ∑ j, ccWeight n j • f (ccNode n j)‖ ≤
      64 / 15 * M / (ρ ^ (n - 1) * (ρ ^ 2 - 1)) := by
  refine norm_integral_sub_sum_smul_le_of_differentiableOn_bernsteinEllipse hρ hf hM (d := n)
    (ccNode_mem_Icc n) (fun j ↦ (ccWeight_pos n j).le)
    (fun k hk ↦ (integral_eq_sum_ccWeight_mul (by simpa using hk)).symm)
    (fun _ hk ↦ sum_ccWeight_mul_eval_T_of_odd (by omega) hk) (by omega)

open OrthogonalPolynomials

/-- **Geometric error bound for Gauss–Legendre quadrature** (Trefethen, 2008, Theorem 4.5).
For a complex differentiable function bounded by `M` on the Bernstein ellipse of parameter
`ρ > 1`, the error of the `(n + 1)`-point rule is at most `(64/15) M ρ^{-2n} / (ρ² - 1)`. -/
theorem norm_integral_sub_gaussLegendre_le_of_differentiableOn_bernsteinEllipse
    [NormedSpace ℂ E] {f : ℂ → E} {ρ M : ℝ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) :
    ‖(∫ t in (-1 : ℝ)..1, f t) - ∑ i, christoffelNumber legendreMeasure (n + 1) i •
      f (zeros legendreMeasure (n + 1) i)‖ ≤ 64 / 15 * M / (ρ ^ (2 * n) * (ρ ^ 2 - 1)) := by
  have hμ := isOrthogonalityMeasure_legendreMeasure
  refine norm_integral_sub_sum_smul_le_of_differentiableOn_bernsteinEllipse hρ hf hM
    (d := 2 * n + 1) (fun i ↦ Set.Ioo_subset_Icc_self
      (hμ.zeros_mem_Ioo ae_mem_Icc_legendreMeasure (n + 1) i))
    (fun i ↦ (hμ.christoffelNumber_pos _ i).le) (fun k hk ↦ ?_)
    (fun _ hk ↦ sum_christoffelNumber_legendreMeasure_mul_eval_T_of_odd _ hk) ?_
  · rw [← integral_legendreMeasure]
    exact (hμ.integral_eq_sum_christoffelNumber (by simp; omega)).symm
  · intro hd
    obtain rfl : n = 0 := by omega
    -- The one-point rule gives -2 on T₂, whose integral is -2/3.
    have hw : ∑ i, christoffelNumber legendreMeasure 1 i = 2 := by
      rw [sum_christoffelNumber hμ (by decide)]
      norm_num [legendreMeasure_def, MeasureTheory.measureReal_restrict_apply_univ,
        Real.volume_real_Icc]
    rw [Fin.sum_univ_one] at hw
    have hT := integral_chebyshevT 2
    norm_num at hT
    rw [hT, Fin.sum_univ_one, zeros_one]
    norm_num [Chebyshev.T_two, integral_legendreMeasure, hw]

end TauCeti
