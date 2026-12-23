/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Complex.Approximation.BernsteinEllipse
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
public import TauCeti.NumericalAnalysis.Quadrature.ClenshawCurtis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Approximation.Chebyshev.Coeff
import TauCeti.Analysis.Complex.Approximation.Chebyshev.Projection
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Integral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Convergence

/-!
# Quadrature errors for analytic integrands

A quadrature rule on `[-1, 1]` with weights `w_j` and nodes `x_j` has the error
`E(f) = ∫_{-1}^{1} f - ∑ w_j f(x_j)`. If `f` is continuous on `[-1, 1]` and its Chebyshev
coefficients `a_k` are absolutely summable, then the Chebyshev series of `f` may be integrated and
evaluated term by term, so that `E(f) = ∑ a_k E(T_k)`
(`ContinuousOn.hasSum_integral_sub_sum_smul`).

Suppose the rule has nonnegative weights and nodes in `[-1, 1]`, is exact on `T_k` for `k ≤ d`
with `d ≥ 2`, and vanishes on `T_k` for odd `k`, as a symmetric rule does. Then only even `k > d`
contribute, each with `|E(T_k)| ≤ 2/15 + 2 = 32/15` by `∫_{-1}^{1} T_k = 2/(1 - k²)` and the weights
summing to `2`. If moreover `f` is complex differentiable and bounded by `M` on the Bernstein
ellipse `E_ρ`, `ρ > 1`, then `‖a_k‖ ≤ 2 M ρ⁻ᵏ`, and summing over the even `k > d` gives

`‖E(f)‖ ≤ (64/15) M / (ρ^{d-1} (ρ² - 1))`.

For the `(n + 1)`-point Clenshaw–Curtis rule, `n ≥ 2`, this is Trefethen's geometric rate
`(64/15) M ρ^{1-n} / (ρ² - 1)`.

## Main results

* `ContinuousOn.hasSum_integral_sub_sum_smul`: the error of a rule with nodes in `[-1, 1]` is the
  sum of the errors on the `T_k` weighted by the Chebyshev coefficients.
* `TauCeti.norm_integral_sub_sum_smul_le_of_differentiableOn_bernsteinEllipse`: the geometric
  bound for a positive rule, exact through degree `d ≥ 2` and vanishing on odd `T_k`.
* `TauCeti.norm_integral_sub_sum_ccWeight_smul_le_of_differentiableOn_bernsteinEllipse`: the
  geometric rate of Clenshaw–Curtis quadrature for analytic integrands.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 19.3,
  (19.6)–(19.7).
-/

public section

noncomputable section

open Polynomial Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {m : ℕ}

/-- **The error of a quadrature rule as a Chebyshev series.** Let `f` be continuous on `[-1, 1]`
with absolutely summable Chebyshev coefficients `a_k`, and let a rule have weights `w_j` and nodes
`x_j ∈ [-1, 1]`. Then its error `∫_{-1}^{1} f - ∑ w_j f(x_j)` is the sum of `E(T_k) a_k`, where
`E(T_k) = ∫_{-1}^{1} T_k - ∑ w_j T_k(x_j)` is the error on the Chebyshev polynomial `T_k`. -/
theorem _root_.ContinuousOn.hasSum_integral_sub_sum_smul [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖)
    (w x : Fin m → ℝ) (hx : ∀ j, x j ∈ Icc (-1) 1) :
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
        exact hf.hasSum_chebyshevCoeff_of_summable_norm hs (Ioc_subset_Icc_self ht))
    simpa only [intervalIntegral.integral_smul_const] using h
  -- The rule is a finite combination of point values of the series.
  have hQ : HasSum (fun k : ℕ ↦ (∑ j, w j * (Chebyshev.T ℝ k).eval (x j)) • chebyshevCoeff f k)
      (∑ j, w j • f (x j)) := by
    have h := hasSum_sum (s := Finset.univ) fun j _ ↦
      (hf.hasSum_chebyshevCoeff_of_summable_norm hs (hx j)).const_smul (w j)
    simpa only [Finset.sum_smul, smul_smul] using h
  simpa only [sub_smul] using hI.sub hQ

/-- On an even Chebyshev polynomial `T_k`, `k ≥ 4`, a rule with nonnegative weights summing to `2`
and nodes in `[-1, 1]` has error at most `2/15 + 2 = 32/15`. -/
private theorem abs_integral_T_sub_sum_le {w x : Fin m → ℝ} (hx : ∀ j, x j ∈ Icc (-1) 1)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 2) {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    |(∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t) - ∑ j, w j * (Chebyshev.T ℝ k).eval (x j)| ≤
      32 / 15 := by
  have hI : |∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t| ≤ 2 / 15 := by
    have hk2 : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
      nlinarith
    rw [integral_chebyshevT]
    simp only [hk, ↓reduceIte]
    rw [abs_div, abs_two, abs_of_neg (by linarith),
      div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hQ : |∑ j, w j * (Chebyshev.T ℝ k).eval (x j)| ≤ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← hsum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hw j)]
    exact mul_le_of_le_one_right (hw j)
      (Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 (hx j)))
  linarith [abs_sub (∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t)
    (∑ j, w j * (Chebyshev.T ℝ k).eval (x j))]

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
polynomials `T_k` of degree `k ≤ d`, `d ≥ 2`, and vanish on `T_k` for every odd `k`, as every rule
with symmetric nodes and weights does. If `f` is complex differentiable and bounded by `M` on the
Bernstein ellipse `E_ρ`, `ρ > 1`, then the error of the rule on `f` is at most
`(64/15) M / (ρ^{d-1} (ρ² - 1))`. -/
theorem norm_integral_sub_sum_smul_le_of_differentiableOn_bernsteinEllipse [NormedSpace ℂ E]
    {f : ℂ → E} {ρ M : ℝ} (hρ : 1 < ρ) (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) {d : ℕ} (hd : 2 ≤ d) {w x : Fin m → ℝ}
    (hx : ∀ j, x j ∈ Icc (-1) 1) (hw : ∀ j, 0 ≤ w j)
    (hexact : ∀ k ≤ d, ∑ j, w j * (Chebyshev.T ℝ k).eval (x j) =
      ∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t)
    (hodd : ∀ k : ℕ, Odd k → ∑ j, w j * (Chebyshev.T ℝ k).eval (x j) = 0) :
    ‖(∫ t in (-1 : ℝ)..1, f t) - ∑ j, w j • f (x j)‖ ≤
      64 / 15 * M / (ρ ^ (d - 1) * (ρ ^ 2 - 1)) := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans
    (hM _ (ofReal_mem_bernsteinEllipse_of_mem_Icc (x := 0) hρ (by norm_num)))
  have hsum : ∑ j, w j = 2 := by
    have h := hexact 0 (Nat.zero_le d)
    norm_num at h
    exact h
  set e : ℕ → ℝ := fun k ↦ (∫ t in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval t) -
    ∑ j, w j * (Chebyshev.T ℝ k).eval (x j) with he
  set a : ℕ → E := fun k ↦ chebyshevCoeff (fun t : ℝ ↦ f t) k
  have hcont : ContinuousOn (fun t : ℝ ↦ f t) (Icc (-1) 1) :=
    hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun _ ht ↦ ofReal_mem_bernsteinEllipse_of_mem_Icc hρ ht
  have H : HasSum (fun k ↦ e k • a k) ((∫ t in (-1 : ℝ)..1, f t) - ∑ j, w j • f (x j)) :=
    hcont.hasSum_integral_sub_sum_smul
      (summable_norm_chebyshevCoeff_of_differentiableOn_bernsteinEllipse hρ hf) w x hx
  -- Only the even degrees `2 (j + s) > d` contribute, where `s = d / 2 + 1`.
  set s := d / 2 + 1
  set g : ℕ → ℕ := fun j ↦ 2 * (j + s) with hg
  have hginj : Function.Injective g := fun i j hij ↦ by simp only [hg] at hij; omega
  have hzero (k : ℕ) (hk : k ∉ range g) : e k • a k = 0 := by
    suffices e k = 0 by rw [this, zero_smul]
    rcases Nat.even_or_odd k with ⟨i, rfl⟩ | hko
    · have hkd : i + i ≤ d := by
        by_contra! hlt
        exact hk ⟨i - s, by simp only [hg]; omega⟩
      simp only [he, hexact _ hkd, sub_self]
    · simp only [he, hodd k hko, integral_chebyshevT, Nat.not_even_iff_odd.mpr hko, ↓reduceIte,
        sub_self]
  have H' := (hginj.hasSum_iff hzero).mpr H
  -- Bound the remaining terms by a geometric series in `ρ⁻²`.
  have hr : (ρ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hρ two_ne_zero)
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left (64 / 15 * M / ρ ^ (2 * s))
  refine (H'.norm_le_of_bounded hgeom fun j ↦ ?_).trans (geometric_tail_le hρ hM₀ (by omega))
  have hgj : g j ≠ 0 := by simp only [hg]; omega
  have hcoeff := norm_chebyshevCoeff_le_of_differentiableOn_bernsteinEllipse hρ hf hM (g j)
  simp only [hgj, ↓reduceIte] at hcoeff
  have hE := abs_integral_T_sub_sum_le hx hw hsum (k := g j) ⟨j + s, by simp only [hg]; ring⟩
    (by simp only [hg]; omega)
  simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs]
  calc |e (g j)| * ‖a (g j)‖ ≤ 32 / 15 * (2 * M / ρ ^ g j) :=
        mul_le_mul hE hcoeff (norm_nonneg _) (by norm_num)
    _ = 64 / 15 * M / ρ ^ (2 * s) * ((ρ ^ 2)⁻¹) ^ j := by
        simp only [hg, inv_pow, ← pow_mul, mul_add, pow_add]
        field_simp
        ring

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
  refine norm_integral_sub_sum_smul_le_of_differentiableOn_bernsteinEllipse hρ hf hM hn
    (ccNode_mem_Icc n) (fun j ↦ (ccWeight_pos n j).le)
    (fun k hk ↦ (integral_eq_sum_ccWeight_mul (by simpa using hk)).symm) fun k hk ↦ ?_
  -- The nodes and weights are symmetric, and `T_k` is odd.
  have h := Fintype.sum_equiv Fin.revPerm
    (fun j ↦ ccWeight n j * (Chebyshev.T ℝ k).eval (ccNode n j))
    (fun j ↦ ccWeight n j.rev * (Chebyshev.T ℝ k).eval (ccNode n j.rev)) fun j ↦ by simp
  simp only [ccWeight_rev, ccNode_rev (by omega : n ≠ 0), Chebyshev.T_eval_neg,
    Int.negOnePow_odd _ (by exact_mod_cast hk.natCast), Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg, Finset.sum_neg_distrib] at h
  linarith

end TauCeti
