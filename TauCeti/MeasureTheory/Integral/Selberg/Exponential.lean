/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Quotient
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Lebesgue.ConvergenceFromBelow
import TauCeti.MeasureTheory.Integral.Selberg.Basic

/-!
# The Selberg integrals with exponential and Gaussian weights

Replacing the Beta weight of Selberg's integral by the Gamma weight or the Gaussian weight gives two
integrals with explicit values. For `0 < c`, `0 < α` and `0 ≤ γ` the Laguerre form is

`∫_{(0, ∞)ⁿ} ∏ᵢ xᵢ ^ (α - 1) exp (-c xᵢ) · |∏_{i<j} (xⱼ - xᵢ)| ^ (2 γ) dx =
  c ^ (-n (α + (n - 1) γ)) ∏_{j<n} Γ(α + j γ) Γ(1 + (j + 1) γ) / Γ(1 + γ)`,

and for `0 < c` and `0 ≤ γ` the Mehta integral is

`∫_{ℝⁿ} exp (-(c / 2) ∑ᵢ xᵢ ^ 2) · |∏_{i<j} (xⱼ - xᵢ)| ^ (2 γ) dx =
  c ^ (-(n / 2 + γ n (n - 1) / 2)) (2 π) ^ (n / 2) ∏_{j<n} Γ(1 + (j + 1) γ) / Γ(1 + γ)`.

At `c = β / 2` or `c = β n / 2` and `γ = β / 2` they are the partition functions of the Laguerre and
Hermite beta ensembles.

Both are limits of Selberg's integral over a growing interval
(`TauCeti.lintegral_selberg_Ioo`): the weight `(1 - c x / N) ^ N` on `(0, N / c)` is at most
`exp (-c x)` and tends to it, and `(1 - (c / 2) x ^ 2 / N) ^ N` on `(-√(2 N / c), √(2 N / c))` is at
most `exp (-(c / 2) x ^ 2)` and tends to it. The integrals converge by
`TauCeti.tendsto_setLIntegral_univ_pi_ofReal_prod_mul_one_sub_div_pow`, which does not need the
limit to be integrable, and the Gamma products converge by `Real.tendsto_rpow_mul_Gamma_div_Gamma`
and `Real.tendsto_two_rpow_mul_rpow_mul_Gamma_sq_div_Gamma`.

## Main results

* `TauCeti.lintegral_laguerre_selberg`, `TauCeti.integrableOn_laguerre_selberg` and
  `TauCeti.integral_laguerre_selberg`: the Laguerre form of Selberg's integral.
* `TauCeti.lintegral_mehta`, `TauCeti.integrable_mehta` and `TauCeti.integral_mehta`: the Mehta
  integral.

## References

* M. L. Mehta, *Random Matrices*, third edition, Elsevier (2004), Chapter 17.
* P. J. Forrester, S. O. Warnaar, *The importance of the Selberg integral*, Bull. Amer. Math. Soc.
  45 (2008), 489–534.
-/

public section

open Filter MeasureTheory Matrix Set Topology
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {α γ c : ℝ}

/-- Selberg's integral over `(0, N / c)ⁿ` with weight `x ^ (α - 1) (1 - c x / N) ^ N`. -/
private theorem setLIntegral_laguerre_approx (hc : 0 < c) (hα : 0 < α) (hγ : 0 ≤ γ) (n : ℕ)
    {N : ℕ} (hN : 0 < N) :
    ∫⁻ x in Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) (N / c),
        ENNReal.ofReal ((∏ i, x i ^ (α - 1) * (1 - c * x i / N) ^ N) *
          |(vandermonde x).det| ^ (2 * γ)) =
      ENNReal.ofReal (c ^ (-(n * (α + (n - 1) * γ))) * ∏ j ∈ Finset.range n,
        ((N : ℝ) ^ (α + (n + j - 1) * γ - j * γ) *
          (Real.Gamma (N + 1 + j * γ) / Real.Gamma (N + 1 + (α + (n + j - 1) * γ))) *
            (Real.Gamma (α + j * γ) * Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ)))) := by
  have hN' : (0 : ℝ) < N := mod_cast hN
  have hr : 0 < N / c := div_pos hN' hc
  have h := lintegral_selberg_Ioo hr hα (β := N + 1) (by positivity) hγ n
  have hfac (t : ℝ) : t ^ (α - 1) * (1 - c * t / N) ^ N =
      (N / c) ^ (-N : ℝ) * ((t - 0) ^ (α - 1) * (N / c - t) ^ ((N : ℝ) + 1 - 1)) := by
    have hsub : N / c - t = N / c * (1 - c * t / N) := by field_simp
    simp only [sub_zero, add_sub_cancel_right, Real.rpow_neg hr.le, Real.rpow_natCast, hsub,
      mul_pow]
    field_simp
  -- Collect the powers of `N / c`, and distribute the power of `N` over the factors.
  have hpow : (N / c) ^ (-N * n : ℝ) *
      (N / c - 0) ^ (n * (α + ((N : ℝ) + 1) - 1 + (n - 1) * γ)) =
      c ^ (-(n * (α + (n - 1) * γ))) *
        ∏ _j ∈ Finset.range n, (N : ℝ) ^ (α + (n - 1) * γ) := by
    have hexp : -N * n + n * (α + ((N : ℝ) + 1) - 1 + (n - 1) * γ) = n * (α + (n - 1) * γ) := by
      ring
    have hprod : ∏ _j ∈ Finset.range n, (N : ℝ) ^ (α + (n - 1) * γ) =
        (N : ℝ) ^ (n * (α + (n - 1) * γ)) := by
      rw [Finset.prod_const, Finset.card_range, ← Real.rpow_mul_natCast hN'.le, mul_comm]
    rw [sub_zero, ← Real.rpow_add hr, hexp, hprod, Real.div_rpow hN'.le hc.le, Real.rpow_neg hc.le]
    ring
  have hfactor (j : ℕ) : (N : ℝ) ^ (α + (n - 1) * γ) *
      (Real.Gamma (α + j * γ) * Real.Gamma (N + 1 + j * γ) * Real.Gamma (1 + (j + 1) * γ) /
        (Real.Gamma (α + (N + 1) + (n + j - 1) * γ) * Real.Gamma (1 + γ))) =
      (N : ℝ) ^ (α + (n + j - 1) * γ - j * γ) *
        (Real.Gamma (N + 1 + j * γ) / Real.Gamma (N + 1 + (α + (n + j - 1) * γ))) *
          (Real.Gamma (α + j * γ) * Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ)) := by
    have hexp : α + (n + j - 1) * γ - j * γ = α + (n - 1) * γ := by ring
    have harg : (N : ℝ) + 1 + (α + (n + j - 1) * γ) = α + (N + 1) + (n + j - 1) * γ := by ring
    rw [hexp, harg]
    ring
  simp only [hfac, ENNReal.ofReal_prod_rpow_mul_mul _ hr.le, Finset.card_fin]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, ← ENNReal.ofReal_mul (by positivity)]
  simp only [← hfactor]
  rw [Finset.prod_mul_distrib, ← mul_assoc, hpow, mul_assoc]

private theorem measurable_laguerre_selberg_integrand (c α γ : ℝ) (n : ℕ) :
    Measurable fun x : Fin n → ℝ ↦
      (∏ i, x i ^ (α - 1) * Real.exp (-(c * x i))) * |(vandermonde x).det| ^ (2 * γ) := by
  fun_prop

private theorem ae_laguerre_selberg_integrand_nonneg (c α γ : ℝ) (n : ℕ) :
    0 ≤ᵐ[volume.restrict (Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ))] fun x : Fin n → ℝ ↦
      (∏ i, x i ^ (α - 1) * Real.exp (-(c * x i))) * |(vandermonde x).det| ^ (2 * γ) :=
  ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun _ hx ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ mul_nonneg
      (Real.rpow_nonneg (mem_Ioi.1 (hx i trivial)).le _) (Real.exp_pos _).le)
      (Real.rpow_nonneg (abs_nonneg _) _)

/-- **The Laguerre form of Selberg's integral**, in the form of an extended nonnegative integral.
For `0 < c`, `0 < α` and `0 ≤ γ`, the integral over the positive orthant of
`∏ xᵢ ^ (α - 1) exp (-c xᵢ) · |∏_{i < j} (xⱼ - xᵢ)| ^ (2 γ)` is `c ^ (-n (α + (n - 1) γ))` times
`∏_{j < n} Γ(α + j γ) Γ(1 + (j + 1) γ) / Γ(1 + γ)`. -/
theorem lintegral_laguerre_selberg (hc : 0 < c) (hα : 0 < α) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫⁻ x in Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ),
        ENNReal.ofReal ((∏ i, x i ^ (α - 1) * Real.exp (-(c * x i))) *
          |(vandermonde x).det| ^ (2 * γ)) =
      ENNReal.ofReal (c ^ (-(n * (α + (n - 1) * γ))) * ∏ j ∈ Finset.range n,
        Real.Gamma (α + j * γ) * Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ)) := by
  have hbox (N : ℕ) : Ioi (0 : ℝ) ∩ {t | c * t < N} = Ioo 0 (N / c) := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo, lt_div_iff₀' hc]
  have key := tendsto_setLIntegral_univ_pi_ofReal_prod_mul_one_sub_div_pow
    (volume : Measure (Fin n → ℝ)) (ρ := fun t ↦ t ^ (α - 1)) (g := fun t ↦ c * t)
    (G := fun x ↦ |(vandermonde x).det| ^ (2 * γ)) measurableSet_Ioi (by fun_prop)
    (fun t ht ↦ Real.rpow_nonneg (mem_Ioi.1 ht).le _) (by fun_prop) (by fun_prop)
  simp only [hbox] at key
  refine tendsto_nhds_unique key (Tendsto.congr' ((eventually_gt_atTop 0).mono fun N hN ↦
    (setLIntegral_laguerre_approx hc hα hγ n hN).symm) (ENNReal.tendsto_ofReal ?_))
  refine Tendsto.const_mul _ (tendsto_finsetProd _ fun j _ ↦ ?_)
  simpa only [one_mul, Function.comp_def] using
    ((Real.tendsto_rpow_mul_Gamma_div_Gamma (j * γ) (α + (n + j - 1) * γ)).comp
      tendsto_natCast_atTop_atTop).mul_const
        (Real.Gamma (α + j * γ) * Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ))

/-- The integrand of the Laguerre form of Selberg's integral is integrable over the positive orthant
for `0 < c`, `0 < α` and `0 ≤ γ`. -/
theorem integrableOn_laguerre_selberg (hc : 0 < c) (hα : 0 < α) (hγ : 0 ≤ γ) (n : ℕ) :
    IntegrableOn (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (α - 1) * Real.exp (-(c * x i))) *
      |(vandermonde x).det| ^ (2 * γ)) (Set.univ.pi fun _ ↦ Ioi (0 : ℝ)) := by
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (measurable_laguerre_selberg_integrand c α γ n).aestronglyMeasurable
    (ae_laguerre_selberg_integrand_nonneg c α γ n), lintegral_laguerre_selberg hc hα hγ]
  exact ENNReal.ofReal_ne_top

/-- **The Laguerre form of Selberg's integral**. For `0 < c`, `0 < α` and `0 ≤ γ`, the integral
over the positive orthant of `∏ xᵢ ^ (α - 1) exp (-c xᵢ) · |∏_{i < j} (xⱼ - xᵢ)| ^ (2 γ)` is
`c ^ (-n (α + (n - 1) γ)) ∏_{j < n} Γ(α + j γ) Γ(1 + (j + 1) γ) / Γ(1 + γ)`. -/
theorem integral_laguerre_selberg (hc : 0 < c) (hα : 0 < α) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫ x in Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ),
        (∏ i, x i ^ (α - 1) * Real.exp (-(c * x i))) * |(vandermonde x).det| ^ (2 * γ) =
      c ^ (-(n * (α + (n - 1) * γ))) * ∏ j ∈ Finset.range n,
        Real.Gamma (α + j * γ) * Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_laguerre_selberg_integrand_nonneg c α γ n)
    (measurable_laguerre_selberg_integrand c α γ n).aestronglyMeasurable,
    lintegral_laguerre_selberg hc hα hγ, ENNReal.toReal_ofReal]
  positivity

/-- The powers of `2` and `M` that turn Selberg's integral over a symmetric interval into a
product of convergent factors. -/
private theorem two_rpow_mul_rpow_eq_prod {M : ℝ} (hM : 0 < M) (K γ : ℝ) (n : ℕ) :
    2 ^ (n * (K + (n - 1) * γ)) * M ^ (n / 2 + γ * (n * (n - 1) / 2)) =
      ∏ j ∈ Finset.range n, 2 ^ (K + (n + j - 1) * γ) *
        M ^ (1 / 2 + (n + j - 1) * γ - 2 * (j * γ)) * 2 ^ (-(j * γ)) := by
  have hj (j : ℕ) : (2 : ℝ) ^ (K + (n + j - 1) * γ) *
      M ^ (1 / 2 + (n + j - 1) * γ - 2 * (j * γ)) * 2 ^ (-(j * γ)) =
      2 ^ (K + (n - 1) * γ) * M ^ (1 / 2 + (n - 1) * γ - γ * j) := by
    rw [mul_right_comm, ← Real.rpow_add two_pos]
    congr 2 <;> ring
  have htwo : ∏ _j ∈ Finset.range n, (2 : ℝ) ^ (K + (n - 1) * γ) =
      2 ^ (n * (K + (n - 1) * γ)) := by
    rw [Finset.prod_const, Finset.card_range, ← Real.rpow_mul_natCast two_pos.le, mul_comm]
  have hexp : ∑ j ∈ Finset.range n, (1 / 2 + (n - 1) * γ - γ * j) =
      n / 2 + γ * (n * (n - 1) / 2) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_natCast,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  simp only [hj, Finset.prod_mul_distrib, htwo, ← Real.rpow_sum_of_pos hM, hexp]

/-- Selberg's integral over `(-√(2 N / c), √(2 N / c))ⁿ` with weight
`(1 - (c / 2) x ^ 2 / N) ^ N`. -/
private theorem setLIntegral_mehta_approx (hc : 0 < c) (hγ : 0 ≤ γ) (n : ℕ) {N : ℕ}
    (hN : 0 < N) :
    ∫⁻ x in Set.univ.pi fun _ : Fin n ↦ Ioo (-√(2 * N / c)) √(2 * N / c),
        ENNReal.ofReal ((∏ i, (1 - c / 2 * x i ^ 2 / N) ^ N) *
          |(vandermonde x).det| ^ (2 * γ)) =
      ENNReal.ofReal ((2 / c) ^ (n / 2 + γ * (n * (n - 1) / 2)) * ∏ j ∈ Finset.range n,
        (2 ^ (2 * N + 1 + (n + j - 1) * γ) * (N : ℝ) ^ (1 / 2 + (n + j - 1) * γ - 2 * (j * γ)) *
          (Real.Gamma (N + 1 + j * γ) ^ 2 / Real.Gamma (2 * N + 2 + (n + j - 1) * γ)) *
            (2 ^ (-(j * γ)) * (Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ))))) := by
  have hN' : (0 : ℝ) < N := mod_cast hN
  set R : ℝ := 2 * N / c with hR
  have hR0 : 0 < R := by positivity
  have hr : 0 < √R := Real.sqrt_pos.2 hR0
  have h := lintegral_selberg_Ioo (neg_lt_self hr) (α := N + 1) (β := N + 1) (by positivity)
    (by positivity) hγ n
  have hfac (t : ℝ) : (1 - c / 2 * t ^ 2 / N) ^ N =
      R ^ (-N : ℝ) * ((t - -√R) ^ ((N : ℝ) + 1 - 1) * (√R - t) ^ ((N : ℝ) + 1 - 1)) := by
    have hsq : (t - -√R) * (√R - t) = R * (1 - c / 2 * t ^ 2 / N) := by
      rw [show (t - -√R) * (√R - t) = √R ^ 2 - t ^ 2 by ring, Real.sq_sqrt hR0.le, hR]
      field_simp
    simp only [add_sub_cancel_right, Real.rpow_neg hR0.le, Real.rpow_natCast]
    rw [← mul_pow, hsq, mul_pow, inv_mul_cancel_left₀ (by positivity)]
  -- Collect the powers of `2`, `N` and `2 / c`, and distribute them over the factors.
  have hpow : R ^ (-N * n : ℝ) * (√R - -√R) ^ (n * ((N : ℝ) + 1 + (N + 1) - 1 + (n - 1) * γ)) =
      (2 / c) ^ (n / 2 + γ * (n * (n - 1) / 2)) * ∏ j ∈ Finset.range n,
        2 ^ (2 * N + 1 + (n + j - 1) * γ) *
          (N : ℝ) ^ (1 / 2 + (n + j - 1) * γ - 2 * (j * γ)) * 2 ^ (-(j * γ)) := by
    have hlength : √R - -√R = 2 * √R := by ring
    have hexp : (n : ℝ) * (N + 1 + (N + 1) - 1 + (n - 1) * γ) =
        n * (2 * N + 1 + (n - 1) * γ) := by ring
    have hsqrt : R ^ (-N * n : ℝ) * √R ^ (n * (2 * N + 1 + (n - 1) * γ)) =
        R ^ (n / 2 + γ * (n * (n - 1) / 2)) := by
      rw [← Real.rpow_div_two_eq_sqrt _ hR0.le, ← Real.rpow_add hR0]
      congr 1
      ring
    have hbase : R ^ (n / 2 + γ * (n * (n - 1) / 2)) =
        (2 / c) ^ (n / 2 + γ * (n * (n - 1) / 2)) * (N : ℝ) ^ (n / 2 + γ * (n * (n - 1) / 2)) := by
      rw [← Real.mul_rpow (by positivity) hN'.le, hR, mul_div_right_comm]
    rw [← two_rpow_mul_rpow_eq_prod hN', hlength, hexp, Real.mul_rpow two_pos.le hr.le]
    linear_combination 2 ^ (n * (2 * N + 1 + (n - 1) * γ)) * (hsqrt.trans hbase)
  have hfactor (j : ℕ) : 2 ^ (2 * N + 1 + (n + j - 1) * γ) *
      (N : ℝ) ^ (1 / 2 + (n + j - 1) * γ - 2 * (j * γ)) * 2 ^ (-(j * γ)) *
        (Real.Gamma (N + 1 + j * γ) * Real.Gamma (N + 1 + j * γ) * Real.Gamma (1 + (j + 1) * γ) /
          (Real.Gamma (N + 1 + (N + 1) + (n + j - 1) * γ) * Real.Gamma (1 + γ))) =
      2 ^ (2 * N + 1 + (n + j - 1) * γ) * (N : ℝ) ^ (1 / 2 + (n + j - 1) * γ - 2 * (j * γ)) *
        (Real.Gamma (N + 1 + j * γ) ^ 2 / Real.Gamma (2 * N + 2 + (n + j - 1) * γ)) *
          (2 ^ (-(j * γ)) * (Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ))) := by
    have harg : (N : ℝ) + 1 + (N + 1) + (n + j - 1) * γ = 2 * N + 2 + (n + j - 1) * γ := by ring
    rw [harg]
    ring
  simp only [hfac, ENNReal.ofReal_prod_rpow_mul_mul _ hR0.le, Finset.card_fin]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, ← ENNReal.ofReal_mul (by positivity)]
  simp only [← hfactor]
  rw [Finset.prod_mul_distrib, ← mul_assoc, hpow, mul_assoc]

/-- **The Mehta integral**, in the form of an extended nonnegative integral. For `0 < c` and
`0 ≤ γ`, the integral over `ℝⁿ` of `exp (-(c / 2) ∑ xᵢ ^ 2) · |∏_{i < j} (xⱼ - xᵢ)| ^ (2 γ)` is
`c ^ (-(n / 2 + γ n (n - 1) / 2)) (2 π) ^ (n / 2) ∏_{j < n} Γ(1 + (j + 1) γ) / Γ(1 + γ)`. -/
theorem lintegral_mehta (hc : 0 < c) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-(c / 2 * ∑ i, x i ^ 2)) *
        |(vandermonde x).det| ^ (2 * γ)) =
      ENNReal.ofReal (c ^ (-(n / 2 + γ * (n * (n - 1) / 2))) * (2 * Real.pi) ^ (n / 2 : ℝ) *
        ∏ j ∈ Finset.range n, Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ)) := by
  have hbox (N : ℕ) : {t : ℝ | c / 2 * t ^ 2 < N} = Ioo (-√(2 * N / c)) √(2 * N / c) := by
    ext t
    rw [mem_ofPred_eq, mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg t), sq_abs, lt_div_iff₀ hc]
    constructor <;> intro h <;> linarith
  have key := tendsto_setLIntegral_univ_pi_ofReal_prod_mul_one_sub_div_pow
    (volume : Measure (Fin n → ℝ)) (ρ := fun _ ↦ 1) (g := fun t ↦ c / 2 * t ^ 2)
    (G := fun x ↦ |(vandermonde x).det| ^ (2 * γ)) MeasurableSet.univ measurable_const
    (fun _ _ ↦ zero_le_one) (by fun_prop) (by fun_prop)
  simp only [univ_inter, hbox, one_mul, pi_univ, Measure.restrict_univ, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum] at key
  refine (tendsto_nhds_unique key (Tendsto.congr' ((eventually_gt_atTop 0).mono fun N hN ↦
    (setLIntegral_mehta_approx hc hγ n hN).symm) (ENNReal.tendsto_ofReal (Tendsto.const_mul _
      (tendsto_finsetProd _ fun j _ ↦ ((Real.tendsto_two_rpow_mul_rpow_mul_Gamma_sq_div_Gamma
        (j * γ) ((n + j - 1) * γ)).comp tendsto_natCast_atTop_atTop).mul_const _))))).trans ?_
  have htwo : ∏ j ∈ Finset.range n, (2 : ℝ) ^ (-(j * γ)) = 2 ^ (-(γ * (n * (n - 1) / 2))) := by
    rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_neg_distrib, ← Finset.sum_mul,
      Finset.sum_range_natCast, mul_comm]
  -- The powers of `2`, `c` and `π`.
  have hpow : (2 / c) ^ (n / 2 + γ * (n * (n - 1) / 2)) *
      (√Real.pi ^ n * 2 ^ (-(γ * (n * (n - 1) / 2)))) =
      c ^ (-(n / 2 + γ * (n * (n - 1) / 2))) * (2 * Real.pi) ^ (n / 2 : ℝ) := by
    have htwo' : (2 : ℝ) ^ (n / 2 + γ * (n * (n - 1) / 2)) * 2 ^ (-(γ * (n * (n - 1) / 2))) =
        2 ^ (n / 2 : ℝ) := by
      rw [← Real.rpow_add two_pos, add_neg_cancel_right]
    rw [Real.pow_sqrt_eq_rpow Real.pi_pos.le, Real.div_rpow two_pos.le hc.le,
      Real.mul_rpow two_pos.le Real.pi_pos.le, Real.rpow_neg hc.le, ← htwo']
    ring
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, htwo]
  rw [← hpow]
  congr 1
  ring

private theorem measurable_mehta_integrand (c γ : ℝ) (n : ℕ) :
    Measurable fun x : Fin n → ℝ ↦
      Real.exp (-(c / 2 * ∑ i, x i ^ 2)) * |(vandermonde x).det| ^ (2 * γ) := by
  fun_prop

private theorem mehta_integrand_nonneg (c γ : ℝ) (x : Fin n → ℝ) :
    0 ≤ Real.exp (-(c / 2 * ∑ i, x i ^ 2)) * |(vandermonde x).det| ^ (2 * γ) := by
  positivity

/-- The integrand of the Mehta integral is integrable for `0 < c` and `0 ≤ γ`. -/
theorem integrable_mehta (hc : 0 < c) (hγ : 0 ≤ γ) (n : ℕ) :
    Integrable fun x : Fin n → ℝ ↦
      Real.exp (-(c / 2 * ∑ i, x i ^ 2)) * |(vandermonde x).det| ^ (2 * γ) := by
  rw [← lintegral_ofReal_ne_top_iff_integrable
    (measurable_mehta_integrand c γ n).aestronglyMeasurable
    (.of_forall (mehta_integrand_nonneg c γ)), lintegral_mehta hc hγ]
  exact ENNReal.ofReal_ne_top

/-- **The Mehta integral**. For `0 < c` and `0 ≤ γ`, the integral over `ℝⁿ` of
`exp (-(c / 2) ∑ xᵢ ^ 2) · |∏_{i < j} (xⱼ - xᵢ)| ^ (2 γ)` is
`c ^ (-(n / 2 + γ n (n - 1) / 2)) (2 π) ^ (n / 2) ∏_{j < n} Γ(1 + (j + 1) γ) / Γ(1 + γ)`. -/
theorem integral_mehta (hc : 0 < c) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫ x : Fin n → ℝ, Real.exp (-(c / 2 * ∑ i, x i ^ 2)) * |(vandermonde x).det| ^ (2 * γ) =
      c ^ (-(n / 2 + γ * (n * (n - 1) / 2))) * (2 * Real.pi) ^ (n / 2 : ℝ) *
        ∏ j ∈ Finset.range n, Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (mehta_integrand_nonneg c γ))
    (measurable_mehta_integrand c γ n).aestronglyMeasurable, lintegral_mehta hc hγ,
    ENNReal.toReal_ofReal]
  positivity

end TauCeti
