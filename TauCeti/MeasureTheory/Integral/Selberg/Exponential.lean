/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Gamma.Quotient
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedByLimit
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
`TauCeti.tendsto_lintegral_ofReal_prod_mul`, which does not need the limit to be integrable, and the
Gamma products converge by `Real.tendsto_rpow_mul_Gamma_div_Gamma` and
`Real.tendsto_two_pow_mul_rpow_mul_Gamma_sq_div_Gamma`.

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

/-- Moving the indicator of a box into the factors of a product weight. -/
private theorem setLIntegral_pi_ofReal_prod_mul {s : Set ℝ} (hs : MeasurableSet s) (w : ℝ → ℝ)
    (G : (Fin n → ℝ) → ℝ) :
    ∫⁻ x in Set.univ.pi fun _ : Fin n ↦ s, ENNReal.ofReal ((∏ i, w (x i)) * G x) =
      ∫⁻ x, ENNReal.ofReal ((∏ i, s.indicator w (x i)) * G x) := by
  rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ hs)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Set.univ.pi fun _ : Fin n ↦ s
  · rw [indicator_of_mem hx, Finset.prod_congr rfl fun i _ ↦ indicator_of_mem (hx i trivial) w]
  · obtain ⟨i, hi⟩ : ∃ i, x i ∉ s := by simpa using hx
    rw [indicator_of_notMem hx, Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi w),
      zero_mul, ENNReal.ofReal_zero]

private theorem measurable_abs_det_vandermonde_rpow (n : ℕ) (β : ℝ) :
    Measurable fun x : Fin n → ℝ ↦ |(vandermonde x).det| ^ β := by
  simp only [det_vandermonde]
  fun_prop

private theorem prod_eq_pow_mul_prod {f g : Fin n → ℝ} {b : ℝ} (h : ∀ i, f i = b * g i) :
    ∏ i, f i = b ^ n * ∏ i, g i := by
  rw [Finset.prod_congr rfl fun i _ ↦ h i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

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
  have hint (x : Fin n → ℝ) : ENNReal.ofReal ((∏ i, x i ^ (α - 1) * (1 - c * x i / N) ^ N) *
      |(vandermonde x).det| ^ (2 * γ)) = ENNReal.ofReal ((N / c) ^ (-(n * N : ℝ))) *
        ENNReal.ofReal ((∏ i, (x i - 0) ^ (α - 1) * (N / c - x i) ^ ((N : ℝ) + 1 - 1)) *
          |(vandermonde x).det| ^ (2 * γ)) := by
    have hfac (i : Fin n) : (x i - 0) ^ (α - 1) * (N / c - x i) ^ ((N : ℝ) + 1 - 1) =
        (N / c) ^ N * (x i ^ (α - 1) * (1 - c * x i / N) ^ N) := by
      rw [sub_zero, add_sub_cancel_right, Real.rpow_natCast,
        show N / c - x i = N / c * (1 - c * x i / N) by field_simp, mul_pow]
      ring
    rw [prod_eq_pow_mul_prod hfac, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc,
      Real.rpow_neg hr.le, ← Nat.cast_mul, Real.rpow_natCast, ← pow_mul, mul_comm N n,
      inv_mul_cancel₀ (by positivity), one_mul]
  simp only [hint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc, sub_zero, ← Real.rpow_add hr, Real.div_rpow hN'.le hc.le,
    show -((n : ℝ) * N) + n * (α + (N + 1) - 1 + (n - 1) * γ) = (α + (n - 1) * γ) * n by ring,
    Real.rpow_mul_natCast hN'.le, Real.rpow_neg hc.le, mul_comm (n : ℝ) (α + (n - 1) * γ),
    div_eq_inv_mul, mul_assoc]
  congr 2
  rw [show ((N : ℝ) ^ (α + (n - 1) * γ)) ^ n =
      ∏ _j ∈ Finset.range n, (N : ℝ) ^ (α + (n - 1) * γ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show α + (n + j - 1) * γ - j * γ = α + (n - 1) * γ by ring,
    show (N : ℝ) + 1 + (α + (n + j - 1) * γ) = α + (N + 1) + (n + j - 1) * γ by ring]
  field_simp

private theorem measurable_laguerre_selberg_integrand (c α γ : ℝ) (n : ℕ) :
    Measurable fun x : Fin n → ℝ ↦
      (∏ i, x i ^ (α - 1) * Real.exp (-(c * x i))) * |(vandermonde x).det| ^ (2 * γ) :=
  Measurable.mul (by fun_prop) (measurable_abs_det_vandermonde_rpow n _)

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
  let w (N : ℕ) (t : ℝ) : ℝ := t ^ (α - 1) * (1 - c * t / N) ^ N
  let v (t : ℝ) : ℝ := t ^ (α - 1) * Real.exp (-(c * t))
  -- The weights `t ^ (α - 1) (1 - c t / N) ^ N` on `(0, N / c)` are at most `v` and tend to it.
  have hlt {N : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (N / c)) : c * t < N := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc).1 ht.2
  have hv (t : ℝ) : 0 ≤ (Ioi (0 : ℝ)).indicator v t :=
    indicator_nonneg (fun t (ht : 0 < t) ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
      (Real.exp_pos _).le) t
  have h0 (N : ℕ) (t : ℝ) : 0 ≤ (Ioo (0 : ℝ) (N / c)).indicator (w N) t :=
    indicator_nonneg (fun t (ht : t ∈ Ioo (0 : ℝ) (N / c)) ↦ mul_nonneg
      (Real.rpow_nonneg ht.1.le _) (pow_nonneg
        (sub_nonneg.2 (div_le_one_of_le₀ (hlt ht).le N.cast_nonneg)) _)) t
  have hle (N : ℕ) (t : ℝ) :
      (Ioo (0 : ℝ) (N / c)).indicator (w N) t ≤ (Ioi (0 : ℝ)).indicator v t := by
    refine indicator_apply_le' (fun ht ↦ ?_) fun _ ↦ hv t
    rw [indicator_of_mem (mem_Ioi.2 ht.1)]
    exact mul_le_mul_of_nonneg_left (Real.one_sub_div_pow_le_exp_neg (hlt ht).le)
      (Real.rpow_nonneg ht.1.le _)
  have hlim (t : ℝ) : Tendsto (fun N : ℕ ↦ (Ioo (0 : ℝ) (N / c)).indicator (w N) t) atTop
      (𝓝 ((Ioi (0 : ℝ)).indicator v t)) := by
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.2 ht)]
      refine ((Real.tendsto_one_add_div_pow_exp (-(c * t))).const_mul (t ^ (α - 1))).congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (c * t)] with N hN
      have htN : t ∈ Ioo (0 : ℝ) (N / c) := ⟨ht, (lt_div_iff₀ hc).2 (by rwa [mul_comm])⟩
      rw [indicator_of_mem htN, neg_div, ← sub_eq_add_neg]
    · rw [indicator_of_notMem (notMem_Ioi.2 (not_lt.1 ht))]
      exact tendsto_const_nhds.congr fun N ↦
        (indicator_of_notMem (fun h : t ∈ Ioo (0 : ℝ) (N / c) ↦ ht h.1) _).symm
  have key := tendsto_lintegral_ofReal_prod_mul (volume : Measure (Fin n → ℝ))
    (fun N ↦ Measurable.indicator (by fun_prop) measurableSet_Ioo) h0 hle hlim
    (measurable_abs_det_vandermonde_rpow n (2 * γ)) fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  simp only [← setLIntegral_pi_ofReal_prod_mul measurableSet_Ioo,
    ← setLIntegral_pi_ofReal_prod_mul measurableSet_Ioi] at key
  refine tendsto_nhds_unique key (Tendsto.congr' ((eventually_gt_atTop 0).mono fun N hN ↦
    (setLIntegral_laguerre_approx hc hα hγ n hN).symm) (ENNReal.tendsto_ofReal ?_))
  refine Tendsto.const_mul _ (tendsto_finsetProd _ fun j _ ↦ ?_)
  simpa only [one_mul] using
    (Real.tendsto_rpow_mul_Gamma_div_Gamma (j * γ) (α + (n + j - 1) * γ)).mul_const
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
  refine mul_nonneg (Real.rpow_nonneg hc.le _) (Finset.prod_nonneg fun j _ ↦
    div_nonneg (mul_nonneg ?_ ?_) ?_) <;> exact (Real.Gamma_pos_of_pos (by positivity)).le

private theorem sum_range_natCast (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) = n * (n - 1) / 2 := by
  rw [← Nat.cast_sum, Finset.sum_range_id, ← Nat.choose_two_right, Nat.cast_choose_two]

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
  simp only [hj]
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hM, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_range_natCast, Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_comm (n : ℝ), Real.rpow_mul_natCast two_pos.le]
  congr 2
  ring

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
  have hint (x : Fin n → ℝ) : ENNReal.ofReal ((∏ i, (1 - c / 2 * x i ^ 2 / N) ^ N) *
      |(vandermonde x).det| ^ (2 * γ)) = ENNReal.ofReal (R ^ (-(n * N : ℝ))) *
        ENNReal.ofReal ((∏ i, (x i - -√R) ^ ((N : ℝ) + 1 - 1) * (√R - x i) ^ ((N : ℝ) + 1 - 1)) *
          |(vandermonde x).det| ^ (2 * γ)) := by
    have hfac (i : Fin n) : (x i - -√R) ^ ((N : ℝ) + 1 - 1) * (√R - x i) ^ ((N : ℝ) + 1 - 1) =
        R ^ N * (1 - c / 2 * x i ^ 2 / N) ^ N := by
      have hsq : (x i - -√R) * (√R - x i) = R * (1 - c / 2 * x i ^ 2 / N) := by
        rw [show (x i - -√R) * (√R - x i) = √R ^ 2 - x i ^ 2 by ring, Real.sq_sqrt hR0.le, hR]
        field_simp
      rw [add_sub_cancel_right, Real.rpow_natCast, Real.rpow_natCast, ← mul_pow, hsq, mul_pow]
    rw [prod_eq_pow_mul_prod hfac, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc,
      Real.rpow_neg hR0.le, ← Nat.cast_mul, Real.rpow_natCast, ← pow_mul, mul_comm N n,
      inv_mul_cancel₀ (by positivity), one_mul]
  -- Collect the powers of `2`, `N` and `2 / c`.
  have hpow : R ^ (-(n * N : ℝ)) * (√R - -√R) ^ (n * ((N : ℝ) + 1 + (N + 1) - 1 + (n - 1) * γ)) =
      (2 / c) ^ (n / 2 + γ * (n * (n - 1) / 2)) * (2 ^ (n * (2 * N + 1 + (n - 1) * γ)) *
        (N : ℝ) ^ (n / 2 + γ * (n * (n - 1) / 2))) := by
    rw [sub_neg_eq_add, ← two_mul, Real.mul_rpow two_pos.le hr.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hR0.le, mul_left_comm, ← Real.rpow_add hR0,
      mul_left_comm ((2 / c) ^ (n / 2 + γ * (n * (n - 1) / 2)) : ℝ),
      ← Real.mul_rpow (by positivity) hN'.le]
    congr 2
    · ring
    · rw [hR]
      ring
    · ring
  simp only [hint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc, hpow, two_rpow_mul_rpow_eq_prod hN', mul_assoc, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show (N : ℝ) + 1 + (N + 1) + (n + j - 1) * γ = 2 * N + 2 + (n + j - 1) * γ by ring]
  ring

/-- **The Mehta integral**, in the form of an extended nonnegative integral. For `0 < c` and
`0 ≤ γ`, the integral over `ℝⁿ` of `exp (-(c / 2) ∑ xᵢ ^ 2) · |∏_{i < j} (xⱼ - xᵢ)| ^ (2 γ)` is
`c ^ (-(n / 2 + γ n (n - 1) / 2)) (2 π) ^ (n / 2) ∏_{j < n} Γ(1 + (j + 1) γ) / Γ(1 + γ)`. -/
theorem lintegral_mehta (hc : 0 < c) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-(c / 2 * ∑ i, x i ^ 2)) *
        |(vandermonde x).det| ^ (2 * γ)) =
      ENNReal.ofReal (c ^ (-(n / 2 + γ * (n * (n - 1) / 2))) * (2 * Real.pi) ^ (n / 2 : ℝ) *
        ∏ j ∈ Finset.range n, Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ)) := by
  let w (N : ℕ) (t : ℝ) : ℝ := (1 - c / 2 * t ^ 2 / N) ^ N
  let v (t : ℝ) : ℝ := Real.exp (-(c / 2 * t ^ 2))
  -- The weights `(1 - (c / 2) t ^ 2 / N) ^ N` on `(-√(2 N / c), √(2 N / c))` are at most `v`
  -- and tend to it.
  have hmem {N : ℕ} {t : ℝ} : t ∈ Ioo (-√(2 * N / c)) √(2 * N / c) ↔ c / 2 * t ^ 2 < N := by
    rw [mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg t), sq_abs, lt_div_iff₀ hc]
    constructor <;> intro h <;> linarith
  have h0 (N : ℕ) (t : ℝ) : 0 ≤ (Ioo (-√(2 * N / c)) √(2 * N / c)).indicator (w N) t :=
    indicator_nonneg (fun t ht ↦ pow_nonneg
      (sub_nonneg.2 (div_le_one_of_le₀ (hmem.1 ht).le N.cast_nonneg)) _) t
  have hle (N : ℕ) (t : ℝ) : (Ioo (-√(2 * N / c)) √(2 * N / c)).indicator (w N) t ≤ v t :=
    indicator_apply_le' (fun ht ↦ Real.one_sub_div_pow_le_exp_neg (hmem.1 ht).le)
      fun _ ↦ (Real.exp_pos _).le
  have hlim (t : ℝ) : Tendsto (fun N : ℕ ↦ (Ioo (-√(2 * N / c)) √(2 * N / c)).indicator (w N) t)
      atTop (𝓝 (v t)) := by
    refine (Real.tendsto_one_add_div_pow_exp (-(c / 2 * t ^ 2))).congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (c / 2 * t ^ 2)] with N hN
    rw [indicator_of_mem (hmem.2 hN), neg_div, ← sub_eq_add_neg]
  have key := tendsto_lintegral_ofReal_prod_mul (volume : Measure (Fin n → ℝ))
    (fun N ↦ Measurable.indicator (by fun_prop) measurableSet_Ioo) h0 hle hlim
    (measurable_abs_det_vandermonde_rpow n (2 * γ)) fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  simp only [← setLIntegral_pi_ofReal_prod_mul measurableSet_Ioo, v, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum] at key
  refine (tendsto_nhds_unique key (Tendsto.congr' ((eventually_gt_atTop 0).mono fun N hN ↦
    (setLIntegral_mehta_approx hc hγ n hN).symm) (ENNReal.tendsto_ofReal (Tendsto.const_mul _
      (tendsto_finsetProd _ fun j _ ↦ (Real.tendsto_two_pow_mul_rpow_mul_Gamma_sq_div_Gamma (j * γ)
        ((n + j - 1) * γ)).mul_const _))))).trans ?_
  have htwo : ∏ j ∈ Finset.range n, (2 : ℝ) ^ (-(j * γ)) = 2 ^ (-(γ * (n * (n - 1) / 2))) := by
    rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_neg_distrib, ← Finset.sum_mul,
      sum_range_natCast, mul_comm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, htwo, Finset.prod_const, Finset.card_range,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le, Real.div_rpow two_pos.le hc.le,
    Real.rpow_add two_pos, Real.rpow_neg hc.le, Real.rpow_neg two_pos.le,
    Real.mul_rpow two_pos.le Real.pi_pos.le, one_div_mul_eq_div]
  congr 1
  field_simp

private theorem measurable_mehta_integrand (c γ : ℝ) (n : ℕ) :
    Measurable fun x : Fin n → ℝ ↦
      Real.exp (-(c / 2 * ∑ i, x i ^ 2)) * |(vandermonde x).det| ^ (2 * γ) :=
  Measurable.mul (by fun_prop) (measurable_abs_det_vandermonde_rpow n _)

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
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ div_nonneg ?_ ?_) <;>
    exact (Real.Gamma_pos_of_pos (by positivity)).le

end TauCeti
